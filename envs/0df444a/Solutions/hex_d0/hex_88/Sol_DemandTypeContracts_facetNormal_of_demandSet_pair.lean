-- Prove2me | solution 1 for DemandTypeContracts.facetNormal_of_demandSet_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:07:37.787056+00:00
-- url     : https://prove2.me/submissions/7521bc05-0f9a-4377-84ee-dff52f2e3543

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

open scoped BigOperators

namespace DemandTypeContracts

/-- A finite family of positive reals has a positive common lower bound. -/
theorem exists_pos_lower_bound {ι : Type} [Fintype ι] (P : ι → Prop) (a : ι → ℝ)
    (h : ∀ i, P i → 0 < a i) : ∃ g : ℝ, 0 < g ∧ ∀ i, P i → g ≤ a i := by
  classical
  by_cases hs : (Finset.univ.filter P).Nonempty
  · refine ⟨(Finset.univ.filter P).inf' hs a, ?_, ?_⟩
    · obtain ⟨i, hi, hia⟩ := Finset.exists_mem_eq_inf' hs a
      rw [hia]
      exact h i (Finset.mem_filter.mp hi).2
    · intro i hi
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  · refine ⟨1, one_pos, fun i hi => ?_⟩
    exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ hs

theorem exists_demanded {n : ℕ} (f : Valuation n) (p : Price n) :
    ∃ S, IsDemanded f p S := by
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image Finset.univ (buyerUtility f p)
    Finset.univ_nonempty
  exact ⟨S, fun T => hS T (Finset.mem_univ _)⟩

theorem bundleCost_eq_sum_indicator {n : ℕ} (p : Price n) (S : Bundle n) :
    bundleCost p S = ∑ i, p i * ((indicator S i : ℤ) : ℝ) := by
  classical
  unfold bundleCost indicator
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ S),
      p i * (((if i ∈ S then (1 : ℤ) else 0 : ℤ)) : ℝ) = ∑ i ∈ S, p i := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp [hi]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
      p i * (((if i ∈ S then (1 : ℤ) else 0 : ℤ)) : ℝ) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2, add_zero]

theorem bundleCost_sub_le {n : ℕ} (p q : Price n) (S : Bundle n) :
    |bundleCost q S - bundleCost p S| ≤ n * dist q p := by
  unfold bundleCost
  rw [← Finset.sum_sub_distrib]
  calc |∑ i ∈ S, (q i - p i)| ≤ ∑ i ∈ S, |q i - p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, dist q p := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← Real.dist_eq]
        exact dist_le_pi_dist q p i
    _ = S.card * dist q p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * dist q p := by
        apply mul_le_mul_of_nonneg_right _ dist_nonneg
        have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this
        exact_mod_cast this

theorem indicator_sub_ternary {n : ℕ} (S T : Bundle n) :
    IsTernary (fun i => indicator S i - indicator T i) := by
  intro i
  unfold indicator
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

theorem indicator_sub_ne_zero {n : ℕ} {S T : Bundle n} (h : S ≠ T) :
    (fun i => indicator S i - indicator T i : SignedVector n) ≠ 0 := by
  intro h0
  apply h
  ext i
  have := congrFun h0 i
  unfold indicator at this
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- Lemma D.2 (⇐): if exactly two bundles `S ≠ T` are demanded at `p`, then `χ_S - χ_T` is a
facet normal. -/
theorem facetNormal_of_demandSet_pair_aux {n : ℕ} (f : Valuation n) (p : Price n)
    (S T : Bundle n) (hST : S ≠ T) (hD : demandSet f p = {S, T}) :
    IsFacetNormal f (fun i => indicator S i - indicator T i) := by
  classical
  refine ⟨indicator_sub_ternary S T, indicator_sub_ne_zero hST, p, ?_⟩
  have hSd : IsDemanded f p S := by
    have : S ∈ demandSet f p := by rw [hD]; simp
    exact this
  have hTd : IsDemanded f p T := by
    have : T ∈ demandSet f p := by rw [hD]; simp
    exact this
  set m := buyerUtility f p S with hm
  have hTm : buyerUtility f p T = m := le_antisymm (hSd T) (hTd S)
  have hX : ∀ X, X ≠ S ∧ X ≠ T → 0 < m - buyerUtility f p X := by
    rintro X ⟨hXS, hXT⟩
    have hnot : ¬ IsDemanded f p X := by
      intro hXd
      have : X ∈ demandSet f p := hXd
      rw [hD] at this
      simp at this
      tauto
    unfold IsDemanded at hnot
    push_neg at hnot
    obtain ⟨Y, hY⟩ := hnot
    have := hSd Y
    linarith
  obtain ⟨g, hg, hgX⟩ := exists_pos_lower_bound _ _ hX
  refine ⟨g / (2 * (n + 1)), by positivity, fun q hq => ?_⟩
  have hn : (n : ℝ) * dist q p < g / 2 := by
    have h1 : (n : ℝ) * dist q p ≤ n * (g / (2 * (n + 1))) :=
      mul_le_mul_of_nonneg_left hq.le (Nat.cast_nonneg n)
    have h2 : (n : ℝ) * (g / (2 * (n + 1))) < g / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hcost : ∀ X, |bundleCost q X - bundleCost p X| < g / 2 := fun X =>
    lt_of_le_of_lt (bundleCost_sub_le p q X) hn
  -- every bundle other than S, T is strictly worse than S at q
  have hworse : ∀ X, X ≠ S ∧ X ≠ T → buyerUtility f q X < buyerUtility f q S := by
    intro X hXST
    have h1 := hgX X hXST
    have h2 := abs_lt.mp (hcost X)
    have h3 := abs_lt.mp (hcost S)
    unfold buyerUtility at *
    linarith [h2.1, h2.2, h3.1, h3.2]
  have hsub : demandSet f q ⊆ {S, T} := by
    intro X hX
    by_contra hXn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hXn
    have := hworse X hXn
    have := hX S
    linarith
  -- the utility difference is the normal dot product
  have hdiff : buyerUtility f q S - buyerUtility f q T =
      -normalDot (q - p) (fun i => indicator S i - indicator T i) := by
    have hS := bundleCost_eq_sum_indicator q S
    have hT := bundleCost_eq_sum_indicator q T
    have hS' := bundleCost_eq_sum_indicator p S
    have hT' := bundleCost_eq_sum_indicator p T
    have hpm : buyerUtility f p S = buyerUtility f p T := by rw [hTm]
    unfold buyerUtility at hpm ⊢
    unfold normalDot
    have : ∑ i, (q - p) i * (((indicator S i - indicator T i : ℤ)) : ℝ) =
        (∑ i, q i * ((indicator S i : ℤ) : ℝ) - ∑ i, q i * ((indicator T i : ℤ) : ℝ)) -
        (∑ i, p i * ((indicator S i : ℤ) : ℝ) - ∑ i, p i * ((indicator T i : ℤ) : ℝ)) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.sub_apply, Int.cast_sub]
      ring
    rw [this, ← hS, ← hT, ← hS', ← hT']
    linarith
  unfold locus
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h1
    -- both S and T are demanded at q
    have hfin : (demandSet f q).Finite := Set.toFinite _
    have hboth : demandSet f q = {S, T} := by
      apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
      rw [Set.ncard_pair hST]
      omega
    have hSq : IsDemanded f q S := by
      have : S ∈ demandSet f q := by rw [hboth]; simp
      exact this
    have hTq : IsDemanded f q T := by
      have : T ∈ demandSet f q := by rw [hboth]; simp
      exact this
    have := le_antisymm (hSq T) (hTq S)
    linarith
  · intro h0
    have heq : buyerUtility f q S = buyerUtility f q T := by linarith
    obtain ⟨Y, hY⟩ := exists_demanded f q
    have hY' : Y = S ∨ Y = T := by
      have := hsub (show Y ∈ demandSet f q from hY)
      simpa using this
    have hSq : IsDemanded f q S := by
      rcases hY' with rfl | rfl
      · exact hY
      · intro Z; rw [heq]; exact hY Z
    have hTq : IsDemanded f q T := by
      intro Z; rw [← heq]; exact hSq Z
    have hboth : demandSet f q = {S, T} := by
      apply Set.Subset.antisymm hsub
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl
      · exact hSq
      · exact hTq
    rw [hboth, Set.ncard_pair hST]
    norm_num

end DemandTypeContracts


open DemandTypeContracts in
theorem solution :
    ∀ {n : ℕ} (f : Valuation n) (p : Price n) (S T : Bundle n), S ≠ T →
      demandSet f p = {S, T} →
        (fun i => indicator S i - indicator T i : SignedVector n) ∈ facetNormals f :=
  fun f p S T h hD => facetNormal_of_demandSet_pair_aux f p S T h hD
