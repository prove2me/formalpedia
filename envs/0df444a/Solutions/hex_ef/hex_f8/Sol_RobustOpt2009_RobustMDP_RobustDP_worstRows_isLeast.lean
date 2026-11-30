-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.worstRows_isLeast
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:32.312056+00:00
-- url     : https://prove2.me/submissions/6a85583a-5633-4eed-aeda-ba482c7773a8

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPAux
open RobustOpt2009.RobustMDP RobustOpt2009.RobustMDP.Robust

variable {n m N : ℕ}

lemma dist_le (u : Control n m N) (P : Transition n m N) (s : ℕ) (q : Fin n → ℝ) :
    ∀ t, t ≤ s → Robust.dist u P s q t = q := by
  intro t
  induction t with
  | zero => intro _; rw [Robust.dist]
  | succ t ih =>
    intro ht
    rw [Robust.dist]
    split_ifs with h1 h2
    · omega
    · rfl
    · exact ih (by omega)

lemma dist_shift (u : Control n m N) (P : Transition n m N) (s : ℕ) (hs : s < N)
    (q : Fin n → ℝ) : ∀ t, s + 1 ≤ t →
    Robust.dist u P s q t = Robust.dist u P (s + 1)
      (fun j => ∑ i, q i * P ⟨s, hs⟩ i (u ⟨s, hs⟩ i) j) t := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro ht
    rcases Nat.eq_or_lt_of_le ht with h | h
    · have hts : t = s := by omega
      subst hts
      rw [dist_le u P (t + 1) _ (t + 1) le_rfl, Robust.dist, dif_pos hs, if_pos le_rfl,
        dist_le u P t q t le_rfl]
    · have ih' := ih (by omega)
      rw [Robust.dist, Robust.dist]
      split_ifs with h1 h2 h3 <;> first | omega | rw [ih']

lemma costFrom_ge (D : Data n m N) (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (hs : N ≤ s) (q : Fin n → ℝ) :
    costFrom D u P s q = ∑ i, q i * D.terminal i := by
  unfold costFrom
  rw [dist_le u P s q N hs]
  have : ∀ t : Fin N, ¬ s ≤ t.val := fun t => by have := t.isLt; omega
  simp [this]

lemma costFrom_lt (D : Data n m N) (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (hs : s < N) (q : Fin n → ℝ) :
    costFrom D u P s q = ∑ i, q i * D.cost ⟨s, hs⟩ i (u ⟨s, hs⟩ i) +
      costFrom D u P (s + 1) (fun j => ∑ i, q i * P ⟨s, hs⟩ i (u ⟨s, hs⟩ i) j) := by
  unfold costFrom
  set q' : Fin n → ℝ := fun j => ∑ i, q i * P ⟨s, hs⟩ i (u ⟨s, hs⟩ i) j with hq'
  rw [dist_shift u P s hs q N (by omega)]
  have hpt : ∀ t : Fin N, (if s ≤ t.val then
      ∑ i, Robust.dist u P s q t.val i * D.cost t i (u t i) else 0) =
      (if t = ⟨s, hs⟩ then ∑ i, q i * D.cost ⟨s, hs⟩ i (u ⟨s, hs⟩ i) else 0) +
      (if s + 1 ≤ t.val then ∑ i, Robust.dist u P (s + 1) q' t.val i * D.cost t i (u t i) else 0) := by
    intro t
    by_cases h1 : t = ⟨s, hs⟩
    · subst h1
      simp [dist_le u P s q s le_rfl]
    · have h1' : t.val ≠ s := fun h => h1 (Fin.ext h)
      by_cases h2 : s + 1 ≤ t.val
      · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
        rw [dist_shift u P s hs q t.val h2]
      · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
  rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

lemma simplex_le_one {p : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) (j : Fin n) : p j ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ j)

lemma bdd_image (S : Set (Fin n → ℝ)) (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) := by
  refine ⟨∑ j, |v j|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hp' := hS hp
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hp'.1 j
  have h1 := simplex_le_one hp' j
  calc p j * v j ≤ p j * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |v j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |v j| := one_mul _

lemma exists_max (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hc : IsClosed S)
    (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    ∃ p ∈ S, IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) (∑ j, p j * v j) := by
  have hK : IsCompact S := (isCompact_stdSimplex ℝ (Fin n)).of_isClosed_subset hc hS
  have hcont : ContinuousOn (fun p : Fin n → ℝ => ∑ j, p j * v j) S := by
    apply Continuous.continuousOn
    fun_prop
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨p, hp, ⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmax hx

lemma le_sup (S : Set (Fin n → ℝ)) (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ)
    {p : Fin n → ℝ} (hp : p ∈ S) :
    ∑ j, p j * v j ≤ sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) :=
  le_csSup (bdd_image S hS v) ⟨p, hp, rfl⟩

lemma sup_mono (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (v w : Fin n → ℝ) (hvw : ∀ j, v j ≤ w j) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) ≤
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) := by
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_sup S hS w hp)
  exact mul_le_mul_of_nonneg_left (hvw j) ((hS hp).1 j)

lemma actionValue_mono (M : Model n m N) (t : Fin N) (i : Fin n) (a : Fin m)
    (v w : Fin n → ℝ) (hvw : ∀ j, v j ≤ w j) :
    actionValue M t i a v ≤ actionValue M t i a w := by
  unfold actionValue
  have := sup_mono _ (M.rows_nonempty t i a) (M.rows_simplex t i a) v w hvw
  linarith

lemma policyValue_lt (M : Model n m N) (u : Control n m N) (t : ℕ) (h : t < N) (i : Fin n) :
    policyValue M u t i = actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (policyValue M u (t + 1)) := by
  rw [policyValue, dif_pos h]

lemma policyValue_ge (M : Model n m N) (u : Control n m N) (t : ℕ) (h : N ≤ t) :
    policyValue M u t = M.terminal := by
  rw [policyValue, dif_neg (by omega)]

lemma robustValue_lt (M : Model n m N) (t : ℕ) (h : t < N) (i : Fin n) :
    robustValue M t i = ⨅ a : Fin m, actionValue M ⟨t, h⟩ i a (robustValue M (t + 1)) := by
  rw [robustValue, dif_pos h]

lemma robustValue_ge (M : Model n m N) (t : ℕ) (h : N ≤ t) :
    robustValue M t = M.terminal := by
  rw [robustValue, dif_neg (by omega)]

/-- Cost recursion: one step of the forward cost equals current cost plus cost from the
pushed-forward distribution, and the pushed-forward distribution is nonnegative. -/
lemma step_nonneg (M : Model n m N) (P : Nature M) (u : Control n m N) (t : Fin N)
    (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) (j : Fin n) :
    0 ≤ ∑ i, q i * P.val t i (u t i) j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hq i) ((M.rows_simplex _ _ _ (P.2 t i (u t i))).1 j)

lemma step_sum (P : Transition n m N) (u : Control n m N) (t : Fin N) (q v : Fin n → ℝ) :
    ∑ j, (∑ i, q i * P t i (u t i) j) * v j = ∑ i, q i * ∑ j, P t i (u t i) j * v j := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma cost_le (M : Model n m N) (u : Control n m N) (P : Nature M) :
    ∀ d t, N - t ≤ d → ∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i) →
      costFrom M.toData u P.val t q ≤ ∑ i, q i * policyValue M u t i := by
  intro d
  induction d with
  | zero =>
    intro t ht q _
    rw [costFrom_ge _ _ _ _ (by omega), policyValue_ge _ _ _ (by omega)]
  | succ d ih =>
    intro t ht q hq
    by_cases hN : N ≤ t
    · rw [costFrom_ge _ _ _ _ hN, policyValue_ge _ _ _ hN]
    push Not at hN
    rw [costFrom_lt _ _ _ _ hN]
    have h1 := ih (t + 1) (by omega) _ (step_nonneg M P u ⟨t, hN⟩ q hq)
    rw [step_sum] at h1
    have h2 : ∑ i, q i * M.toData.cost ⟨t, hN⟩ i (u ⟨t, hN⟩ i) +
        ∑ i, q i * ∑ j, P.val ⟨t, hN⟩ i (u ⟨t, hN⟩ i) j * policyValue M u (t + 1) j ≤
        ∑ i, q i * policyValue M u t i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [policyValue_lt M u t hN i, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hq i)
      unfold actionValue
      have := le_sup _ (M.rows_simplex ⟨t, hN⟩ i (u ⟨t, hN⟩ i)) (policyValue M u (t + 1))
        (P.2 ⟨t, hN⟩ i (u ⟨t, hN⟩ i))
      change _ ≤ M.toData.cost _ _ _ + _
      linarith
    linarith

lemma cost_eq (M : Model n m N) (u : Control n m N) (P : Nature M)
    (H : ∀ (t : Fin N) (i : Fin n),
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * policyValue M u (t.val + 1) j) ''
        M.rows t i (u t i)) (∑ j, P.val t i (u t i) j * policyValue M u (t.val + 1) j)) :
    ∀ d t, N - t ≤ d → ∀ q : Fin n → ℝ,
      costFrom M.toData u P.val t q = ∑ i, q i * policyValue M u t i := by
  intro d
  induction d with
  | zero =>
    intro t ht q
    rw [costFrom_ge _ _ _ _ (by omega), policyValue_ge _ _ _ (by omega)]
  | succ d ih =>
    intro t ht q
    by_cases hN : N ≤ t
    · rw [costFrom_ge _ _ _ _ hN, policyValue_ge _ _ _ hN]
    push Not at hN
    rw [costFrom_lt _ _ _ _ hN, ih (t + 1) (by omega), step_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [policyValue_lt M u t hN i, ← mul_add]
    congr 1
    unfold actionValue
    rw [(H ⟨t, hN⟩ i).csSup_eq]

lemma exists_nature (M : Model n m N) (w : ℕ → Fin n → ℝ) :
    ∃ P : Nature M, ∀ (t : Fin N) (i : Fin n) (a : Fin m),
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * w (t.val + 1) j) '' M.rows t i a)
        (∑ j, P.val t i a j * w (t.val + 1) j) := by
  have := fun (t : Fin N) (i : Fin n) (a : Fin m) =>
    exists_max (M.rows t i a) (M.rows_nonempty t i a) (M.rows_closed t i a)
      (M.rows_simplex t i a) (w (t.val + 1))
  choose f hf1 hf2 using this
  exact ⟨⟨f, hf1⟩, hf2⟩

lemma pointMass_nonneg (i : Fin n) : ∀ j, 0 ≤ pointMass i j := by
  intro j; unfold pointMass; split_ifs <;> norm_num

lemma pointMass_sum (i : Fin n) (x : Fin n → ℝ) : ∑ j, pointMass i j * x j = x i := by
  simp [pointMass]

lemma policy_greatest (M : Model n m N) (u : Control n m N) (t : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    IsGreatest (Set.range fun P : Nature M => costFrom M.toData u P.val t q)
      (∑ i, q i * policyValue M u t i) := by
  obtain ⟨P, hP⟩ := exists_nature M (policyValue M u)
  refine ⟨⟨P, cost_eq M u P (fun t i => hP t i (u t i)) _ t le_rfl q⟩, ?_⟩
  rintro _ ⟨P', rfl⟩
  exact cost_le M u P' _ t le_rfl q hq

lemma worstCost_eq (M : Model n m N) (u : Control n m N) (t : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    worstCost M u t q = ∑ i, q i * policyValue M u t i :=
  (policy_greatest M u t q hq).csSup_eq

lemma greedy_value (M : Model n m N) [Nonempty (Fin m)] (u : Control n m N)
    (hu : Greedy M u) : ∀ d t, N - t ≤ d → policyValue M u t = robustValue M t := by
  intro d
  induction d with
  | zero =>
    intro t ht
    rw [policyValue_ge _ _ _ (by omega), robustValue_ge _ _ (by omega)]
  | succ d ih =>
    intro t ht
    by_cases hN : N ≤ t
    · rw [policyValue_ge _ _ _ hN, robustValue_ge _ _ hN]
    push Not at hN
    funext i
    rw [policyValue_lt M u t hN i, robustValue_lt M t hN i, ih (t + 1) (by omega)]
    apply le_antisymm
    · exact le_ciInf fun a => hu ⟨t, hN⟩ i a
    · exact ciInf_le (Set.finite_range _).bddBelow _

lemma robust_le_policy (M : Model n m N) (u : Control n m N) :
    ∀ d t, N - t ≤ d → ∀ i, robustValue M t i ≤ policyValue M u t i := by
  intro d
  induction d with
  | zero =>
    intro t ht i
    rw [policyValue_ge _ _ _ (by omega), robustValue_ge _ _ (by omega)]
  | succ d ih =>
    intro t ht i
    by_cases hN : N ≤ t
    · rw [policyValue_ge _ _ _ hN, robustValue_ge _ _ hN]
    push Not at hN
    rw [policyValue_lt M u t hN i, robustValue_lt M t hN i]
    calc (⨅ a, actionValue M ⟨t, hN⟩ i a (robustValue M (t + 1)))
        ≤ actionValue M ⟨t, hN⟩ i (u ⟨t, hN⟩ i) (robustValue M (t + 1)) :=
          ciInf_le (Set.finite_range _).bddBelow _
      _ ≤ _ := actionValue_mono M _ _ _ _ _ (ih (t + 1) (by omega))

lemma exists_greedy (M : Model n m N) [Nonempty (Fin m)] : ∃ u : Control n m N, Greedy M u := by
  have := fun (t : Fin N) (i : Fin n) =>
    Finite.exists_min (fun a : Fin m => actionValue M t i a (robustValue M (t.val + 1)))
  choose u hu using this
  exact ⟨u, hu⟩


lemma worst_lower (M : Model n m N) [Nonempty (Fin m)] (P : Nature M) (hP : WorstRows M P)
    (u : Control n m N) :
    ∀ d t, N - t ≤ d → ∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i) →
      ∑ i, q i * robustValue M t i ≤ costFrom M.toData u P.val t q := by
  intro d
  induction d with
  | zero =>
    intro t ht q _
    rw [costFrom_ge _ _ _ _ (by omega), robustValue_ge _ _ (by omega)]
  | succ d ih =>
    intro t ht q hq
    by_cases hN : N ≤ t
    · rw [costFrom_ge _ _ _ _ hN, robustValue_ge _ _ hN]
    push Not at hN
    rw [costFrom_lt _ _ _ _ hN]
    have h1 := ih (t + 1) (by omega) _ (step_nonneg M P u ⟨t, hN⟩ q hq)
    rw [step_sum] at h1
    have h2 : ∑ i, q i * robustValue M t i ≤
        ∑ i, q i * M.toData.cost ⟨t, hN⟩ i (u ⟨t, hN⟩ i) +
        ∑ i, q i * ∑ j, P.val ⟨t, hN⟩ i (u ⟨t, hN⟩ i) j * robustValue M (t + 1) j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [robustValue_lt M t hN i, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hq i)
      have hmax := (hP ⟨t, hN⟩ i (u ⟨t, hN⟩ i)).csSup_eq
      have hle := ciInf_le (Set.finite_range
        (fun a : Fin m => actionValue M ⟨t, hN⟩ i a (robustValue M (t + 1)))).bddBelow (u ⟨t, hN⟩ i)
      unfold actionValue at hle
      simp only at hle hmax
      rw [hmax] at hle
      exact hle
    linarith
end RDPAux

open RobustOpt2009.RobustMDP RDPAux in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (P : Robust.Nature M) (hP : Robust.WorstRows M P) (t : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    IsLeast (Set.range fun u : Robust.Control n m N => Robust.costFrom M.toData u P.val t q)
      (∑ i, q i * Robust.robustValue M t i) := by
  obtain ⟨u0, hu0⟩ := exists_greedy M
  have hgv : ∀ s, Robust.policyValue M u0 s = Robust.robustValue M s :=
    fun s => greedy_value M u0 hu0 _ s le_rfl
  refine ⟨⟨u0, ?_⟩, ?_⟩
  · have H : ∀ (s : Fin N) (i : Fin n),
        IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * Robust.policyValue M u0 (s.val + 1) j) ''
          M.rows s i (u0 s i)) (∑ j, P.val s i (u0 s i) j * Robust.policyValue M u0 (s.val + 1) j) := by
      intro s i
      rw [hgv]
      exact hP s i (u0 s i)
    simp only
    rw [cost_eq M u0 P H _ t le_rfl q, hgv]
  · rintro _ ⟨u, rfl⟩
    exact worst_lower M P hP u _ t le_rfl q hq
