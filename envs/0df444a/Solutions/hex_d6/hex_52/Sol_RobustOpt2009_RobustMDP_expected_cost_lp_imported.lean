-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.expected_cost_lp_imported
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:14:29.584393+00:00
-- url     : https://prove2.me/submissions/dedd8948-9d17-4b6e-807e-4f19a1d22923

import Definitions.hex_cd.hex_fc.Def_RobustOpt2009_RobustMDP_FixedPolicy

namespace RobustOpt2009.RobustMDP
namespace FixedPolicy


lemma backward_le {n N : ℕ} (A B : ℕ → Fin n → ℝ) (hN : A N ≤ B N)
    (hstep : ∀ t, t < N → A (t + 1) ≤ B (t + 1) → A t ≤ B t) :
    ∀ t, t ≤ N → A t ≤ B t := by
  have key : ∀ d t, t + d = N → A t ≤ B t := by
    intro d
    induction d with
    | zero => intro t ht; have : t = N := by omega
              subst this; exact hN
    | succ d ih =>
      intro t ht
      exact hstep t (by omega) (ih (t + 1) (by omega))
  intro t ht
  exact key (N - t) t (by omega)

lemma backward_eq {n N : ℕ} (A B : ℕ → Fin n → ℝ) (hN : A N = B N)
    (hstep : ∀ t, t < N → A (t + 1) = B (t + 1) → A t = B t) :
    ∀ t, t ≤ N → A t = B t := by
  have key : ∀ d t, t + d = N → A t = B t := by
    intro d
    induction d with
    | zero => intro t ht; have : t = N := by omega
              subst this; exact hN
    | succ d ih =>
      intro t ht
      exact hstep t (by omega) (ih (t + 1) (by omega))
  intro t ht
  exact key (N - t) t (by omega)

lemma dist_of_le {n m N : ℕ} (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (q : Fin n → ℝ) {t : ℕ} (h : t ≤ s) : dist u P s q t = q := by
  induction t with
  | zero => rw [dist]
  | succ t ih =>
    rw [dist]
    by_cases ht : t < N
    · rw [dif_pos ht, if_neg (by omega)]
    · rw [dif_neg ht]; exact ih (by omega)

lemma dist_succ {n m N : ℕ} (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (q : Fin n → ℝ) {t : ℕ} (h : t < N) (hs : s ≤ t) :
    dist u P s q (t + 1) =
      fun j => ∑ i, dist u P s q t i * P ⟨t, h⟩ i (u ⟨t, h⟩ i) j := by
  rw [dist, dif_pos h, if_pos hs]

lemma costFrom_eq_of_bellman {n m N : ℕ} (D : Data n m N) (u : Control n m N)
    (P : Transition n m N) (V : ℕ → Fin n → ℝ) (hN : V N = D.terminal)
    (hV : ∀ (t : ℕ) (h : t < N) (i : Fin n),
      V t i = D.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) + ∑ j, P ⟨t, h⟩ i (u ⟨t, h⟩ i) j * V (t + 1) j)
    (s : ℕ) (hs : s ≤ N) (q : Fin n → ℝ) :
    costFrom D u P s q = ∑ i, q i * V s i := by
  set g : ℕ → ℝ := fun r => if h : r < N then
      (if s ≤ r then ∑ i, dist u P s q r i * D.cost ⟨r, h⟩ i (u ⟨r, h⟩ i) else 0) else 0 with hg
  have key : ∀ t, s ≤ t → t ≤ N →
      ∑ i, q i * V s i = ∑ r ∈ Finset.range t, g r + ∑ i, dist u P s q t i * V t i := by
    intro t hst
    induction t, hst using Nat.le_induction with
    | base =>
      intro _
      have h0 : ∑ r ∈ Finset.range s, g r = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have : r < s := Finset.mem_range.mp hr
        simp only [hg]
        split_ifs <;> first | rfl | omega
      rw [h0, dist_of_le u P s q (le_refl s)]; simp
    | succ t hst ih =>
      intro ht
      have htN : t < N := by omega
      rw [ih (by omega), Finset.sum_range_succ]
      have e1 : g t = ∑ i, dist u P s q t i * D.cost ⟨t, htN⟩ i (u ⟨t, htN⟩ i) := by
        simp only [hg]; rw [dif_pos htN, if_pos hst]
      have e2 : ∑ i, dist u P s q (t + 1) i * V (t + 1) i =
          ∑ i, dist u P s q t i * (∑ j, P ⟨t, htN⟩ i (u ⟨t, htN⟩ i) j * V (t + 1) j) := by
        rw [dist_succ u P s q htN hst]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have e3 : ∑ i, dist u P s q t i * V t i =
          g t + ∑ i, dist u P s q (t + 1) i * V (t + 1) i := by
        rw [e1, e2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hV t htN i]; ring
      rw [add_assoc, ← e3]
  have h1 := key N hs le_rfl
  have h2 : (∑ t : Fin N, if s ≤ t.val then
      ∑ i, dist u P s q t.val i * D.cost t i (u t i) else 0) = ∑ r ∈ Finset.range N, g r := by
    rw [← Fin.sum_univ_eq_sum_range g N]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hg, dif_pos t.isLt]
  unfold costFrom
  rw [h2, h1, hN]

lemma sum_pointMass {n : ℕ} (i : Fin n) (V : Fin n → ℝ) : ∑ j, pointMass i j * V j = V i := by
  simp [pointMass]

noncomputable def polV {n m N : ℕ} (D : Data n m N) (u : Control n m N)
    (P : Transition n m N) (t : ℕ) : Fin n → ℝ :=
  if h : t < N then fun i => D.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) +
    ∑ j, P ⟨t, h⟩ i (u ⟨t, h⟩ i) j * polV D u P (t + 1) j
  else D.terminal
termination_by N - t

lemma polV_lt {n m N : ℕ} (D : Data n m N) (u : Control n m N) (P : Transition n m N)
    {t : ℕ} (h : t < N) (i : Fin n) :
    polV D u P t i = D.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) +
      ∑ j, P ⟨t, h⟩ i (u ⟨t, h⟩ i) j * polV D u P (t + 1) j := by
  conv_lhs => rw [polV]
  rw [dif_pos h]

lemma polV_N {n m N : ℕ} (D : Data n m N) (u : Control n m N) (P : Transition n m N) :
    polV D u P N = D.terminal := by
  rw [polV, dif_neg (lt_irrefl N)]

lemma costFrom_eq_polV {n m N : ℕ} (D : Data n m N) (u : Control n m N)
    (P : Transition n m N) (s : ℕ) (hs : s ≤ N) (q : Fin n → ℝ) :
    costFrom D u P s q = ∑ i, q i * polV D u P s i :=
  costFrom_eq_of_bellman D u P (polV D u P) (polV_N D u P) (fun t h i => polV_lt D u P h i) s hs q

lemma sum_mul_le_of_le {n : ℕ} (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) (a b : Fin n → ℝ)
    (h : ∀ i, a i ≤ b i) : ∑ i, q i * a i ≤ ∑ i, q i * b i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hq i)


end FixedPolicy

end RobustOpt2009.RobustMDP

open RobustOpt2009.RobustMDP

theorem solution {n m N : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (D : FixedPolicy.Data n m N) (u : FixedPolicy.Control n m N)
    (P : FixedPolicy.Transition n m N)
    (hP : ∀ t i a, P t i a ∈ stdSimplex ℝ (Fin n))
    (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n)) :
    IsGreatest
      {x : ℝ | ∃ v : Fin (N + 1) → Fin n → ℝ,
        v (Fin.last N) = D.terminal ∧
        (∀ (t : Fin N) (i : Fin n), v t.castSucc i ≤
          D.cost t i (u t i) + ∑ j, P t i (u t i) j * v t.succ j) ∧
        x = ∑ i, q i * v 0 i}
      (FixedPolicy.costFrom D u P 0 q) := by
  have hPnn : ∀ t i a j, 0 ≤ P t i a j := fun t i a j => (hP t i a).1 j
  have hqnn : ∀ i, 0 ≤ q i := fun i => hq.1 i
  have hcost : FixedPolicy.costFrom D u P 0 q =
      ∑ i, q i * FixedPolicy.polV D u P 0 i :=
    FixedPolicy.costFrom_eq_polV D u P 0 (Nat.zero_le _) q
  refine ⟨?_, ?_⟩
  · refine ⟨fun k => FixedPolicy.polV D u P k.val, ?_, ?_, ?_⟩
    · simp [FixedPolicy.polV_N]
    · intro t i
      simp only [Fin.val_castSucc, Fin.val_succ]
      exact le_of_eq (FixedPolicy.polV_lt D u P t.isLt i)
    · rw [hcost]; simp
  · rintro x ⟨v, hvN, hv, rfl⟩
    rw [hcost]
    set w : ℕ → Fin n → ℝ := fun k => if h : k < N + 1 then v ⟨k, h⟩ else 0 with hw
    have hwle : ∀ t, t ≤ N → w t ≤ FixedPolicy.polV D u P t := by
      apply FixedPolicy.backward_le
      · have : w N = v (Fin.last N) := by
          simp only [hw]; rw [dif_pos (by omega)]; rfl
        rw [this, hvN, FixedPolicy.polV_N]
      · intro t ht ih i
        have h1 : w t = v (Fin.castSucc (⟨t, ht⟩ : Fin N)) := by
          simp only [hw]; rw [dif_pos (by omega)]; rfl
        have h2 : w (t + 1) = v (Fin.succ (⟨t, ht⟩ : Fin N)) := by
          simp only [hw]; rw [dif_pos (by omega)]; rfl
        rw [h1, FixedPolicy.polV_lt D u P ht i]
        refine le_trans (hv ⟨t, ht⟩ i) ?_
        rw [← h2]
        gcongr with j _
        · exact hPnn _ _ _ _
        · exact ih j
    have h0 : w 0 = v 0 := by
      simp only [hw]; rw [dif_pos (by omega)]; rfl
    refine FixedPolicy.sum_mul_le_of_le q hqnn _ _ fun i => ?_
    have := hwle 0 (Nat.zero_le _) i
    rwa [h0] at this

