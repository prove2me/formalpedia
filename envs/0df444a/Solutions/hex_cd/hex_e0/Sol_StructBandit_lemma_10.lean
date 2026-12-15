-- Prove2me | solution 1 for StructBandit.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:17:00.050226+00:00
-- url     : https://prove2.me/submissions/a71e1b32-41a3-4c97-9a11-f448e79dd6d1

import Mathlib
import Definitions.hex_a6.hex_b3.Def_StructBandit_dusaPolicy

open scoped BigOperators
open StructBandit

namespace SB10

variable {X : Type*} [Fintype X] [Nonempty X] {R : Finset ℝ}

open Classical in
lemma pullCount_cons (p : X × R) (h : History R X) (x : X) :
    pullCount (p :: h) x = pullCount h x + if p.1 = x then 1 else 0 := by
  classical
  unfold pullCount
  rw [List.countP_cons]
  simp

/-- potential -/
noncomputable def Phi (w : ℕ) (h : History R X) : ℕ := ∑ x, min (pullCount h x) w

lemma Phi_mono (w : ℕ) (p : X × R) (h : History R X) : Phi w h ≤ Phi w (p :: h) := by
  unfold Phi
  refine Finset.sum_le_sum fun x _ => min_le_min ?_ le_rfl
  rw [pullCount_cons]; exact Nat.le_add_right _ _

lemma Phi_succ (w : ℕ) (p : X × R) (h : History R X) (hp : pullCount h p.1 < w) :
    Phi w h + 1 ≤ Phi w (p :: h) := by
  unfold Phi
  refine Nat.succ_le_of_lt (Finset.sum_lt_sum (fun x _ => min_le_min ?_ le_rfl)
    ⟨p.1, Finset.mem_univ _, ?_⟩)
  · rw [pullCount_cons]; exact Nat.le_add_right _ _
  · rw [pullCount_cons, if_pos rfl, min_eq_left hp.le, min_eq_left (Nat.succ_le_of_lt hp)]
    exact Nat.lt_succ_self _

lemma step_init {S : Set (R → X → ℝ)} (ε : ℝ) {V : Type*} (rules : DusaRules S V) (v : V)
    (h : History R X) (st : DState R X) (hlen : h.length < Fintype.card X) :
    (dusaStep S ε rules v h st).2 = st := by
  unfold dusaStep; rw [if_pos hlen]

lemma step_exploit {S : Set (R → X → ℝ)} (ε : ℝ) {V : Type*} (rules : DusaRules S V) (v : V)
    (h : History R X) (st : DState R X) (hlen : ¬ h.length < Fintype.card X)
    (ht : passesTest S ε h st) :
    (dusaStep S ε rules v h st).2 = st := by
  unfold dusaStep; rw [if_neg hlen, if_pos ht]

lemma step_explore_s {S : Set (R → X → ℝ)} (ε : ℝ) {V : Type*} (rules : DusaRules S V) (v : V)
    (h : History R X) (st : DState R X) (hlen : ¬ h.length < Fintype.card X)
    (ht : ¬ passesTest S ε h st) :
    (dusaStep S ε rules v h st).2.s = st.s + 1 := by
  unfold dusaStep; rw [if_neg hlen, if_neg ht]

lemma step_explore_arm {S : Set (R → X → ℝ)} (ε : ℝ) {V : Type*} (rules : DusaRules S V) (v : V)
    (h : History R X) (st : DState R X) (hlen : ¬ h.length < Fintype.card X)
    (ht : ¬ passesTest S ε h st)
    (hc : Finset.univ.inf' Finset.univ_nonempty (fun x => (pullCount h x : ℝ)) ≤
      ε * st.s / (1 + Real.log (1 + st.s))) :
    (dusaStep S ε rules v h st).1 = rules.leastPick v h (argminOn Finset.univ (pullCount h)) := by
  unfold dusaStep; rw [if_neg hlen, if_neg ht]
  simp only []
  rw [if_pos hc]

lemma inf_mono (p : X × R) (h : History R X) :
    Finset.univ.inf' Finset.univ_nonempty (fun x => (pullCount h x : ℝ)) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun x => (pullCount (p :: h) x : ℝ)) := by
  refine Finset.le_inf' _ _ fun x _ => le_trans (Finset.inf'_le _ (Finset.mem_univ x)) ?_
  rw [pullCount_cons]; exact_mod_cast Nat.le_add_right _ _

lemma inv {S : Set (R → X → ℝ)} (ε : ℝ) {V : Type*} (rules : DusaRules S V) (v : V)
    (s₀ s₁ w : ℕ) (τ : ℝ)
    (hK : ∀ s' : ℕ, s₀ ≤ s' → s' < s₁ → τ ≤ ε * (s' : ℝ) / (1 + Real.log (1 + (s' : ℝ)))) :
    ∀ h : History R X, IsDusaHistory S ε rules v h → (dusaState S ε rules v h).s ≤ s₁ →
      Finset.univ.inf' Finset.univ_nonempty (fun x => (pullCount h x : ℝ)) ≤ τ →
      (∃ x, pullCount h x < w) → (dusaState S ε rules v h).s - s₀ ≤ Phi w h := by
  intro h
  induction h with
  | nil =>
    intro _ _ _ _
    simp [dusaState]
  | cons p h ih =>
    intro hh hs hinf hx
    obtain ⟨hh', hp⟩ := hh
    have hst : dusaState S ε rules v (p :: h) =
        if h.length + 1 = Fintype.card X then ⟨0, rules.eta0 v (p :: h), rules.mu0 v (p :: h)⟩
        else (dusaStep S ε rules v h (dusaState S ε rules v h)).2 := rfl
    by_cases hc : h.length + 1 = Fintype.card X
    · rw [hst, if_pos hc]; simp
    rw [hst, if_neg hc] at hs ⊢
    have hinf' := le_trans (inf_mono p h) hinf
    obtain ⟨x, hxw⟩ := hx
    have hxw' : pullCount h x < w := by
      rw [pullCount_cons] at hxw; omega
    by_cases hlen : h.length < Fintype.card X
    · rw [step_init ε rules v h _ hlen] at hs ⊢
      exact le_trans (ih hh' hs hinf' ⟨x, hxw'⟩) (Phi_mono w p h)
    by_cases htest : passesTest S ε h (dusaState S ε rules v h)
    · rw [step_exploit ε rules v h _ hlen htest] at hs ⊢
      exact le_trans (ih hh' hs hinf' ⟨x, hxw'⟩) (Phi_mono w p h)
    rw [step_explore_s ε rules v h _ hlen htest] at hs ⊢
    have ih' := ih hh' (by omega) hinf' ⟨x, hxw'⟩
    by_cases hlt : (dusaState S ε rules v h).s < s₀
    · omega
    have hcond := le_trans hinf' (hK _ (not_lt.1 hlt) (by omega))
    have harm : p.1 = rules.leastPick v h (argminOn Finset.univ (pullCount h)) := by
      rw [hp]; exact step_explore_arm ε rules v h _ hlen htest hcond
    have hne : (argminOn (Finset.univ : Finset X) (pullCount h)).Nonempty := by
      obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ (pullCount h) Finset.univ_nonempty
      exact ⟨y, by unfold argminOn; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
    have hmem := rules.leastPick_mem v h _ hne
    rw [← harm] at hmem
    unfold argminOn at hmem
    have hmin := (Finset.mem_filter.1 hmem).2 x (Finset.mem_univ _)
    have := Phi_succ w p h (lt_of_le_of_lt hmin hxw')
    omega

end SB10

open SB10 in
theorem solution {X : Type*} [Fintype X] [Nonempty X] {R : Finset ℝ} {S : Set (R → X → ℝ)}
    (hS : IsStructureSet S) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / (Fintype.card X : ℝ))
    {V : Type*} (rules : DusaRules S V) (v : V) (h : History R X)
    (hh : IsDusaHistory S ε rules v h) (hX : IsExplorationAt S ε rules v h)
    (hs : 2 / ε < ((dusaState S ε rules v h).s : ℝ)) :
    ε * (⌈((dusaState S ε rules v h).s : ℝ) / 4 /
          (1 + Real.log (1 + ((dusaState S ε rules v h).s : ℝ)))⌉₊ : ℝ)
      ≤ Finset.univ.inf' Finset.univ_nonempty (fun x => (pullCount h x : ℝ)) := by
  classical
  set s := (dusaState S ε rules v h).s with hsdef
  set n := Fintype.card X with hn
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hεn : ε * n < 1 := by rwa [lt_div_iff₀ hnpos] at hε1
  have hε1' : ε < 1 := by nlinarith
  have hs2 : 2 < ε * s := by rwa [div_lt_iff₀ hε0, mul_comm] at hs
  have hsn : (2 * n : ℝ) < s := by nlinarith
  have hsnN : 2 * n < s := by exact_mod_cast hsn
  have hs3 : (3 : ℝ) ≤ s := by
    have : 3 ≤ s := by omega
    exact_mod_cast this
  set k := s / 2 with hk
  set q := k / n with hq
  have hkn : n ≤ k := by omega
  have hq1 : 1 ≤ q := Nat.div_pos hkn hn1
  have hqk : n * q ≤ k := Nat.mul_div_le k n
  have hkq : k < n * (q + 1) := Nat.lt_mul_div_succ k hn1
  have hsq : s < 2 * (n * (q + 1)) := by omega
  have hsqR : (s : ℝ) < 2 * ((n : ℝ) * ((q : ℝ) + 1)) := by exact_mod_cast hsq
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  set L := 1 + Real.log (1 + (s : ℝ)) with hL
  have hL2 : 2 ≤ L := by
    have : (1 : ℝ) ≤ Real.log (1 + (s : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hLpos : 0 < L := by linarith
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x₁, _, hx₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x => (pullCount h x : ℝ))
  have hmin : ∀ x, pullCount h x₁ ≤ pullCount h x := by
    intro x
    have := Finset.inf'_le (fun x => (pullCount h x : ℝ)) (Finset.mem_univ x)
    rw [hx₁] at this
    exact_mod_cast this
  rw [hx₁] at hcon
  set m := ⌈(s : ℝ) / 4 / L⌉₊ with hm
  have ha0 : 0 ≤ (s : ℝ) / 4 / L := by positivity
  -- two claims
  have hAB : (∀ s' : ℕ, s - k ≤ s' → s' < s →
        (pullCount h x₁ : ℝ) ≤ ε * (s' : ℝ) / (1 + Real.log (1 + (s' : ℝ)))) ∧
      pullCount h x₁ < q := by
    by_cases h0 : pullCount h x₁ = 0
    · refine ⟨fun s' _ _ => ?_, by omega⟩
      rw [h0]
      have : 0 ≤ Real.log (1 + (s' : ℝ)) := Real.log_nonneg (by simp)
      simp only [Nat.cast_zero]
      positivity
    · have h1 : (1 : ℝ) ≤ (pullCount h x₁ : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have hm1 : (1 : ℝ) < (m : ℝ) := by
        by_contra hle
        rw [not_lt] at hle
        have : ε * (m : ℝ) ≤ ε * 1 := mul_le_mul_of_nonneg_left hle hε0.le
        linarith
      have hm1N : 1 < m := by exact_mod_cast hm1
      have ha1 : (1 : ℝ) < (s : ℝ) / 4 / L := by
        have := Nat.lt_ceil.1 hm1N
        simpa using this
      have hmlt : (m : ℝ) < (s : ℝ) / 4 / L + 1 := Nat.ceil_lt_add_one ha0
      have hbound : (pullCount h x₁ : ℝ) < ε * ((s : ℝ) / 2 / L) := by
        have h2 : (m : ℝ) < (s : ℝ) / 2 / L := by
          have : (s : ℝ) / 2 / L = 2 * ((s : ℝ) / 4 / L) := by ring
          linarith
        have := mul_lt_mul_of_pos_left h2 hε0
        linarith
      constructor
      · intro s' hs0 hs1
        have hs'R : (s : ℝ) / 2 ≤ (s' : ℝ) := by
          have : s ≤ 2 * s' := by omega
          have : (s : ℝ) ≤ 2 * (s' : ℝ) := by exact_mod_cast this
          linarith
        have hs'lt : (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1.le
        have hlog0 : 0 ≤ Real.log (1 + (s' : ℝ)) := Real.log_nonneg (by simp)
        have hL' : 1 + Real.log (1 + (s' : ℝ)) ≤ L := by
          have := Real.log_le_log (by positivity : (0 : ℝ) < 1 + (s' : ℝ))
            (by linarith : 1 + (s' : ℝ) ≤ 1 + (s : ℝ))
          linarith
        have hdiv : (s : ℝ) / 2 / L ≤ (s' : ℝ) / (1 + Real.log (1 + (s' : ℝ))) :=
          div_le_div₀ (by positivity) hs'R (by linarith) hL'
        have := mul_le_mul_of_nonneg_left hdiv hε0.le
        rw [mul_div_assoc]
        linarith
      · have h3 : (s : ℝ) / 2 / L ≤ (s : ℝ) / 4 := by
          rw [div_le_iff₀ hLpos]; nlinarith
        have h4 : ε * ((s : ℝ) / 2 / L) ≤ ε * ((s : ℝ) / 4) := mul_le_mul_of_nonneg_left h3 hε0.le
        have h5 : ε * ((s : ℝ) / 4) < ((q : ℝ) + 1) / 2 := by
          have h6 : ε * (s : ℝ) < ε * (2 * ((n : ℝ) * ((q : ℝ) + 1))) :=
            mul_lt_mul_of_pos_left hsqR hε0
          have h7 : ε * (2 * ((n : ℝ) * ((q : ℝ) + 1))) = 2 * (ε * n) * ((q : ℝ) + 1) := by ring
          have h8 : 2 * (ε * n) * ((q : ℝ) + 1) ≤ 2 * 1 * ((q : ℝ) + 1) := by
            have : (0 : ℝ) ≤ (q : ℝ) + 1 := by linarith
            nlinarith
          linarith
        have : (pullCount h x₁ : ℝ) < (q : ℝ) := by linarith
        exact_mod_cast this
  obtain ⟨hA, hB⟩ := hAB
  have hinv := inv ε rules v (s - k) s q
    (Finset.univ.inf' Finset.univ_nonempty (fun x => (pullCount h x : ℝ)))
    (by rw [hx₁]; exact hA) h hh le_rfl le_rfl ⟨x₁, hB⟩
  rw [← hsdef] at hinv
  have hPhi : Phi q h < n * q := by
    unfold Phi
    have : ∑ x : X, min (pullCount h x) q < ∑ _x : X, q :=
      Finset.sum_lt_sum (fun x _ => min_le_right _ _)
        ⟨x₁, Finset.mem_univ _, by rw [min_eq_left hB.le]; exact hB⟩
    simpa [hn] using this
  omega
