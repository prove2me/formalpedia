-- Prove2me | solution 1 for DemandTypeContracts.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:15:08.474247+00:00
-- url     : https://prove2.me/submissions/9da6661e-96ee-402e-83cf-a4ceb7ae298c

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model
import Mathlib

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


/-! # Upper envelopes of finitely many lines

Lines `t ↦ t * a X - b X` indexed by a finite type. -/

namespace Env1D

variable {ι : Type} [Fintype ι]

/-- `S` is a maximizer at `t`. -/
def IsMax (a b : ι → ℝ) (t : ℝ) (S : ι) : Prop := ∀ T, t * a T - b T ≤ t * a S - b S

/-- `t` is a kink: two maximizers with different slopes. -/
def IsKink (a b : ι → ℝ) (t : ℝ) : Prop :=
  ∃ S T, IsMax a b t S ∧ IsMax a b t T ∧ a S ≠ a T

theorem exists_max [Nonempty ι] (a b : ι → ℝ) (t : ℝ) : ∃ S, IsMax a b t S := by
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image Finset.univ (fun X => t * a X - b X)
    Finset.univ_nonempty
  exact ⟨S, fun T => hS T (Finset.mem_univ _)⟩

/-- a maximizer of maximal slope -/
theorem exists_max_maxslope [Nonempty ι] (a b : ι → ℝ) (t : ℝ) :
    ∃ S, IsMax a b t S ∧ ∀ X, IsMax a b t X → a X ≤ a S := by
  classical
  obtain ⟨S0, hS0⟩ := exists_max a b t
  have hne : (Finset.univ.filter (fun X => IsMax a b t X)).Nonempty :=
    ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ a hne
  exact ⟨S, (Finset.mem_filter.mp hS).2,
    fun X hX => hmax X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)⟩

/-- a maximizer of minimal slope -/
theorem exists_max_minslope [Nonempty ι] (a b : ι → ℝ) (t : ℝ) :
    ∃ S, IsMax a b t S ∧ ∀ X, IsMax a b t X → a S ≤ a X := by
  classical
  obtain ⟨S0, hS0⟩ := exists_max a b t
  have hne : (Finset.univ.filter (fun X => IsMax a b t X)).Nonempty :=
    ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ a hne
  exact ⟨S, (Finset.mem_filter.mp hS).2,
    fun X hX => hmin X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)⟩

theorem slope_mono {a b : ι → ℝ} {t1 t2 : ℝ} {S T : ι} (hS : IsMax a b t1 S)
    (hT : IsMax a b t2 T) (h12 : t1 < t2) : a S ≤ a T := by
  have h1 := hS T
  have h2 := hT S
  nlinarith

theorem same_line {a b : ι → ℝ} {t1 t2 : ℝ} {S T : ι} (hS : IsMax a b t1 S)
    (hT : IsMax a b t2 T) (hab : a S = a T) : b S = b T := by
  have h1 := hS T
  have h2 := hT S
  rw [hab] at h1 h2
  linarith

/-- If `X` has the same value as a maximizer, it is a maximizer. -/
theorem isMax_of_eq {a b : ι → ℝ} {t : ℝ} {S X : ι} (hS : IsMax a b t S)
    (h : t * a X - b X = t * a S - b S) : IsMax a b t X := by
  intro T; rw [h]; exact hS T

/-- Strict kink lemma: if `S` is the maximal-slope maximizer at `t1`, `T` the minimal-slope
maximizer at `t2 > t1`, and `a S < a T`, then there is a kink strictly between. -/
theorem exists_kink_between [Nonempty ι] (a b : ι → ℝ) :
    ∀ (k : ℕ) (t1 t2 : ℝ) (S T : ι),
      (Finset.univ.filter (fun X => a S < a X ∧ a X < a T)).card ≤ k →
      IsMax a b t1 S → (∀ X, IsMax a b t1 X → a X ≤ a S) →
      IsMax a b t2 T → (∀ X, IsMax a b t2 X → a T ≤ a X) →
      t1 < t2 → a S < a T → ∃ t, t1 < t ∧ t < t2 ∧ IsKink a b t := by
  classical
  intro k
  induction k with
  | zero =>
    intro t1 t2 S T hk hS hSmax hT hTmin h12 hST
    -- the crossing point
    set γ := (b T - b S) / (a T - a S) with hγ
    have hpos : 0 < a T - a S := by linarith
    have hcross : γ * a S - b S = γ * a T - b T := by
      rw [hγ]; field_simp; ring
    have h1 : t1 ≤ γ := by
      rw [hγ, le_div_iff₀ hpos]; have := hS T; linarith
    have h2 : γ ≤ t2 := by
      rw [hγ, div_le_iff₀ hpos]; have := hT S; linarith
    have h1' : t1 < γ := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hTm : IsMax a b t1 T := isMax_of_eq hS (by rw [h]; linarith)
        have := hSmax T hTm; linarith
    have h2' : γ < t2 := by
      rcases h2.lt_or_eq with h | h
      · exact h
      · exfalso
        have hSm : IsMax a b t2 S := isMax_of_eq hT (by rw [← h]; linarith)
        have := hTmin S hSm; linarith
    obtain ⟨X, hX⟩ := exists_max a b γ
    have hXS : a S ≤ a X := slope_mono hS hX h1'
    have hXT : a X ≤ a T := slope_mono hX hT h2'
    rcases hXS.lt_or_eq with hXS' | hXS'
    · rcases hXT.lt_or_eq with hXT' | hXT'
      · exfalso
        have : X ∈ Finset.univ.filter (fun X => a S < a X ∧ a X < a T) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXS', hXT'⟩
        have := Finset.card_pos.mpr ⟨X, this⟩
        omega
      · -- X has T's slope
        have hb := same_line hX hT hXT'
        have hTm : IsMax a b γ T := isMax_of_eq hX (by rw [hXT', hb])
        have hSm : IsMax a b γ S := isMax_of_eq hTm (by linarith)
        exact ⟨γ, h1', h2', S, T, hSm, hTm, ne_of_lt hST⟩
    · have hb := same_line hS hX hXS'
      have hSm : IsMax a b γ S := isMax_of_eq hX (by rw [hXS', hb])
      have hTm : IsMax a b γ T := isMax_of_eq hSm (by linarith)
      exact ⟨γ, h1', h2', S, T, hSm, hTm, ne_of_lt hST⟩
  | succ k ih =>
    intro t1 t2 S T hk hS hSmax hT hTmin h12 hST
    set γ := (b T - b S) / (a T - a S) with hγ
    have hpos : 0 < a T - a S := by linarith
    have hcross : γ * a S - b S = γ * a T - b T := by
      rw [hγ]; field_simp; ring
    have h1 : t1 ≤ γ := by
      rw [hγ, le_div_iff₀ hpos]; have := hS T; linarith
    have h2 : γ ≤ t2 := by
      rw [hγ, div_le_iff₀ hpos]; have := hT S; linarith
    have h1' : t1 < γ := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hTm : IsMax a b t1 T := isMax_of_eq hS (by rw [h]; linarith)
        have := hSmax T hTm; linarith
    have h2' : γ < t2 := by
      rcases h2.lt_or_eq with h | h
      · exact h
      · exfalso
        have hSm : IsMax a b t2 S := isMax_of_eq hT (by rw [← h]; linarith)
        have := hTmin S hSm; linarith
    obtain ⟨X, hX⟩ := exists_max a b γ
    have hXS : a S ≤ a X := slope_mono hS hX h1'
    have hXT : a X ≤ a T := slope_mono hX hT h2'
    rcases hXS.lt_or_eq with hXS' | hXS'
    · rcases hXT.lt_or_eq with hXT' | hXT'
      · by_cases hkink : IsKink a b γ
        · exact ⟨γ, h1', h2', hkink⟩
        · -- all maximizers at γ have slope a X
          have hXmin : ∀ Y, IsMax a b γ Y → a X ≤ a Y := by
            intro Y hY
            by_contra hlt
            exact hkink ⟨X, Y, hX, hY, by intro h; rw [h] at hlt; exact hlt le_rfl⟩
          have hsub : Finset.univ.filter (fun Y => a S < a Y ∧ a Y < a X) ⊂
              Finset.univ.filter (fun Y => a S < a Y ∧ a Y < a T) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXS', hXT'⟩,
                fun h => by have := (Finset.mem_filter.mp h).2.2; linarith⟩
            · intro Y hY
              obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hY
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by linarith⟩
          have hcard := Finset.card_lt_card hsub
          obtain ⟨t, ht1, ht2, hk'⟩ :=
            ih t1 γ S X (by omega) hS hSmax hX hXmin h1' hXS'
          exact ⟨t, ht1, by linarith, hk'⟩
      · have hb := same_line hX hT hXT'
        have hTm : IsMax a b γ T := isMax_of_eq hX (by rw [hXT', hb])
        have hSm : IsMax a b γ S := isMax_of_eq hTm (by linarith)
        exact ⟨γ, h1', h2', S, T, hSm, hTm, ne_of_lt hST⟩
    · have hb := same_line hS hX hXS'
      have hSm : IsMax a b γ S := isMax_of_eq hX (by rw [hXS', hb])
      have hTm : IsMax a b γ T := isMax_of_eq hSm (by linarith)
      exact ⟨γ, h1', h2', S, T, hSm, hTm, ne_of_lt hST⟩

theorem exists_kink_between' [Nonempty ι] (a b : ι → ℝ) (t1 t2 : ℝ) (S T : ι)
    (hS : IsMax a b t1 S) (hSmax : ∀ X, IsMax a b t1 X → a X ≤ a S)
    (hT : IsMax a b t2 T) (hTmin : ∀ X, IsMax a b t2 X → a T ≤ a X)
    (h12 : t1 < t2) (hST : a S < a T) : ∃ t, t1 < t ∧ t < t2 ∧ IsKink a b t :=
  exists_kink_between a b _ t1 t2 S T le_rfl hS hSmax hT hTmin h12 hST

/-- Kinks are finite. -/
theorem kinks_finite (a b : ι → ℝ) : {t | IsKink a b t}.Finite := by
  classical
  apply Set.Finite.subset (Set.finite_range (fun p : ι × ι => (b p.1 - b p.2) / (a p.1 - a p.2)))
  rintro t ⟨S, T, hS, hT, hne⟩
  refine ⟨(S, T), ?_⟩
  have h1 := hS T
  have h2 := hT S
  have heq : t * a S - b S = t * a T - b T := le_antisymm h2 h1
  have hd : a S - a T ≠ 0 := sub_ne_zero.mpr hne
  simp only
  field_simp
  linarith

/-- Positive lower bound over a finset. -/
theorem finset_pos_lb {α : Type} (s : Finset α) (g : α → ℝ) (h : ∀ x ∈ s, 0 < g x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ε ≤ g x := by
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image s g hs
    exact ⟨g x, h x hx, fun y hy => hmin y hy⟩
  · refine ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hs⟩

/-- Persistence: kinks in `(0,1)` cannot disappear under a small perturbation of the
intercepts. -/
theorem kinks_persist [Nonempty ι] (a b : ι → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ b' : ι → ℝ, (∀ X, |b' X - b X| ≤ η) →
      {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink a b t}.ncard ≤
        {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink a b' t}.ncard := by
  classical
  set K := {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink a b t} with hK
  have hKfin : K.Finite := (kinks_finite a b).subset (fun t ht => ht.2)
  set Kf := hKfin.toFinset with hKf
  -- gaps
  have hgap : ∀ t ∈ Kf, ∃ A B, IsMax a b t A ∧ IsMax a b t B ∧ a A < a B := by
    intro t ht
    obtain ⟨-, S, T, hS, hT, hne⟩ := hKfin.mem_toFinset.mp ht
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨S, T, hS, hT, h⟩
    · exact ⟨T, S, hT, hS, h⟩
  choose! A B hA hB hAB using hgap
  obtain ⟨g, hg, hgle⟩ := finset_pos_lb Kf (fun t => a (B t) - a (A t))
    (fun t ht => by have := hAB t ht; linarith)
  -- separation
  obtain ⟨δ1, hδ1, hδ1le⟩ := finset_pos_lb (Kf ×ˢ Kf |>.filter (fun p => p.1 ≠ p.2))
    (fun p => |p.1 - p.2|) (fun p hp => by
      have := (Finset.mem_filter.mp hp).2
      exact abs_pos.mpr (sub_ne_zero.mpr this))
  obtain ⟨δ2, hδ2, hδ2le⟩ := finset_pos_lb Kf (fun t => min t (1 - t)) (fun t ht => by
      obtain ⟨⟨h0, h1⟩, -⟩ := hKfin.mem_toFinset.mp ht
      exact lt_min h0 (by linarith))
  set δ := min (δ1 / 3) (δ2 / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ * g / 8, by positivity, fun b' hb' => ?_⟩
  set K' := {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink a b' t} with hK'
  -- for each kink of `b` find a kink of `b'` nearby
  have hnear : ∀ t ∈ Kf, ∃ s, t - δ < s ∧ s < t + δ ∧ IsKink a b' s := by
    intro t ht
    obtain ⟨S1, hS1, hS1max⟩ := exists_max_maxslope a b' (t - δ)
    obtain ⟨S2, hS2, hS2min⟩ := exists_max_minslope a b' (t + δ)
    obtain ⟨M, hM⟩ := exists_max a b' t
    have hslope : a S1 < a S2 := by
      by_contra hle
      push Not at hle
      have e1 := hS1 (A t)
      have e2 := hS2 (B t)
      have e3 := hA t ht M
      have e4 := hM S1
      have e5 := hM S2
      have e6 := hA t ht (B t)
      have e7 := hB t ht (A t)
      have f1 := abs_le.mp (hb' (A t))
      have f2 := abs_le.mp (hb' (B t))
      have f3 := abs_le.mp (hb' M)
      have hg' := hgle t ht
      have : δ * g ≤ δ * (a (B t) - a (A t)) := mul_le_mul_of_nonneg_left hg' hδpos.le
      nlinarith
    obtain ⟨s, hs1, hs2, hs⟩ := exists_kink_between' a b' (t - δ) (t + δ) S1 S2 hS1 hS1max
      hS2 hS2min (by linarith) hslope
    exact ⟨s, hs1, hs2, hs⟩
  choose! φ hφ1 hφ2 hφ3 using hnear
  have hKeq : K = (Kf : Set ℝ) := by rw [hKf, Set.Finite.coe_toFinset]
  rw [hKeq, Set.ncard_coe_finset]
  have hK'fin : K'.Finite := (kinks_finite a b').subset (fun t ht => ht.2)
  rw [← Set.ncard_coe_finset Kf]
  apply Set.ncard_le_ncard_of_injOn φ _ _ hK'fin
  · intro t ht
    have ht' : t ∈ Kf := ht
    obtain ⟨⟨h0, h1⟩, -⟩ := hKfin.mem_toFinset.mp ht'
    have hle := hδ2le t ht'
    have hδ2' : δ ≤ δ2 / 2 := min_le_right _ _
    refine ⟨⟨?_, ?_⟩, hφ3 t ht'⟩
    · have := hφ1 t ht'; have := min_le_left t (1 - t); linarith
    · have := hφ2 t ht'; have := min_le_right t (1 - t); linarith
  · intro t ht s hs hts
    have ht' : t ∈ Kf := ht
    have hs' : s ∈ Kf := hs
    by_contra hne
    have := hδ1le (t, s) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht', hs'⟩, hne⟩)
    have hδ1' : δ ≤ δ1 / 3 := min_le_left _ _
    have a1 := hφ1 t ht'; have a2 := hφ2 t ht'
    have a3 := hφ1 s hs'; have a4 := hφ2 s hs'
    rw [hts] at a1 a2
    simp only at this
    rcases abs_cases (t - s) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

end Env1D


/-! # Generic points on the moment curve `t ↦ (t, t², …, tⁿ)` -/

namespace GenericCurve

open Polynomial

/-- `k0 + Σ_i k_i t^(i+1)` -/
noncomputable def momentPoly {n : ℕ} (k0 : ℝ) (k : Fin n → ℝ) : ℝ[X] :=
  C k0 + ∑ i : Fin n, C (k i) * X ^ (i.val + 1)

theorem momentPoly_eval {n : ℕ} (k0 : ℝ) (k : Fin n → ℝ) (t : ℝ) :
    (momentPoly k0 k).eval t = k0 + ∑ i : Fin n, k i * t ^ (i.val + 1) := by
  simp [momentPoly, eval_finset_sum]

theorem momentPoly_coeff {n : ℕ} (k0 : ℝ) (k : Fin n → ℝ) (i : Fin n) :
    (momentPoly k0 k).coeff (i.val + 1) = k i := by
  classical
  simp only [momentPoly, coeff_add, coeff_C, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  rw [if_neg (Nat.succ_ne_zero _), zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]; · simp
    intro h
    apply hj
    exact Fin.ext (by omega)
  · intro h; exact absurd (Finset.mem_univ i) h

theorem finite_zeros {n : ℕ} (k0 : ℝ) (k : Fin n → ℝ) (hk : ∃ i, k i ≠ 0) :
    {t : ℝ | k0 + ∑ i : Fin n, k i * t ^ (i.val + 1) = 0}.Finite := by
  obtain ⟨i, hi⟩ := hk
  have hne : momentPoly k0 k ≠ 0 := by
    intro h
    have := momentPoly_coeff k0 k i
    rw [h, coeff_zero] at this
    exact hi this.symm
  apply (Polynomial.finite_setOf_isRoot hne).subset
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ⊢
  rw [IsRoot, momentPoly_eval]
  exact ht

/-- Avoid finitely many finite sets in `(0, ε)`. -/
theorem exists_avoid {β : Type} [Fintype β] (Z : β → Set ℝ) (hZ : ∀ x, (Z x).Finite)
    (ε : ℝ) (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ ∀ x, t ∉ Z x := by
  have hfin : (⋃ x, Z x).Finite := Set.finite_iUnion hZ
  obtain ⟨t, ht, htn⟩ := (Set.Ioo_infinite hε).exists_notMem_finset hfin.toFinset
  refine ⟨t, ht.1, ht.2, fun x hx => htn ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_iUnion.mpr ⟨x, hx⟩

end GenericCurve


open scoped BigOperators

namespace DemandTypeContracts

namespace T41

open Env1D

/-- the rank of an action among the costs -/
noncomputable def rank {n : ℕ} (c : Price n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun k => c k ≤ c i).card

noncomputable def pot {n : ℕ} (c : Price n) (S : Bundle n) : ℕ := ∑ i ∈ S, rank c i

theorem one_le_rank {n : ℕ} (c : Price n) (i : Fin n) : 1 ≤ rank c i :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩

theorem rank_lt {n : ℕ} (c : Price n) {a b : Fin n} (h : c a < c b) : rank c a < rank c b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
    intro hb
    have := (Finset.mem_filter.mp hb).2
    linarith
  · intro k hk
    have := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩

theorem sum_rank {n : ℕ} (c : Price n) (hinj : Function.Injective c) :
    ∑ i, rank c i = n * (n + 1) / 2 := by
  classical
  set A := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => c p.2 ≤ c p.1) with hA
  set B := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => c p.1 ≤ c p.2) with hB
  have hsumA : ∑ i, rank c i = A.card := by
    rw [hA, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [rank, Finset.card_filter]
  have hAB : A.card = B.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩,
        rfl⟩
  have hunion : A ∪ B = Finset.univ := by
    ext p
    simp only [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact le_total _ _
  have hinter : A ∩ B = Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
    ext p
    simp only [hA, hB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact hinj (le_antisymm h2 h1)
    · intro h; rw [h]; exact ⟨le_rfl, le_rfl⟩
  have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
    have : Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) =
        (Finset.univ : Finset (Fin n)).map ⟨fun i => (i, i), fun i j h => by
          simp only [Prod.mk.injEq] at h; exact h.1⟩ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨p.1, Prod.ext rfl h⟩
      · rintro ⟨i, rfl⟩; rfl
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcu := Finset.card_union_add_card_inter A B
  rw [hunion, hinter, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcu
  rw [hsumA]
  have h2 : n * (n + 1) = 2 * A.card := by rw [← hAB] at hcu; nlinarith
  rw [h2, Nat.mul_div_cancel_left _ two_pos]

theorem pot_le {n : ℕ} (c : Price n) (hinj : Function.Injective c) (S : Bundle n) :
    pot c S ≤ n * (n + 1) / 2 := by
  rw [← sum_rank c hinj, pot]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)

/-- utility at the ray price -/
theorem buyerUtility_ray {n : ℕ} (f : Valuation n) (c : Price n) {α : ℝ} (hα : 0 < α)
    (X : Bundle n) :
    buyerUtility f (fun i => c i / α) X = (α * f X - bundleCost c X) / α := by
  unfold buyerUtility bundleCost
  rw [← Finset.sum_div]
  field_simp

theorem buyerUtility_raise {n : ℕ} (f : Valuation n) (p : Price n) (i : Fin n) (δ : ℝ)
    (X : Bundle n) :
    buyerUtility f (onePriceIncrease p i δ) X =
      buyerUtility f p X - if i ∈ X then δ else 0 := by
  classical
  unfold buyerUtility bundleCost onePriceIncrease
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

/-- The ASC step at a kink with exactly two maximizers. -/
theorem pot_step {n : ℕ} (f : Valuation n) (hASC : IsASC f) (c : Price n)
    (hc : priceNonnegative c) {α : ℝ} (hα : 0 < α) {L R : Bundle n}
    (hL : Env1D.IsMax f (bundleCost c) α L) (hR : Env1D.IsMax f (bundleCost c) α R) (hLR : f L < f R)
    (honly : ∀ X, Env1D.IsMax f (bundleCost c) α X → X = L ∨ X = R) :
    pot c L < pot c R := by
  classical
  have hval : α * f L - bundleCost c L = α * f R - bundleCost c R :=
    le_antisymm (hR L) (hL R)
  have hcost : bundleCost c L < bundleCost c R := by nlinarith
  -- an item of R outside L
  have hRL : (R \ L).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hsub : R ⊆ L := Finset.sdiff_eq_empty_iff_subset.mp h
    have : bundleCost c R ≤ bundleCost c L :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hc i)
    linarith
  obtain ⟨i, hi⟩ := hRL
  have hiR : i ∈ R := (Finset.mem_sdiff.mp hi).1
  have hiL : i ∉ L := (Finset.mem_sdiff.mp hi).2
  set p : Price n := fun j => c j / α with hp
  have hpnn : priceNonnegative p := fun j => div_nonneg (hc j) hα.le
  have hu : ∀ X, buyerUtility f p X = (α * f X - bundleCost c X) / α :=
    buyerUtility_ray f c hα
  -- R is demanded at p
  have hRd : IsDemanded f p R := by
    intro T
    rw [hu, hu]
    exact div_le_div_of_nonneg_right (hR T) hα.le
  -- gap for the other bundles
  have hothers : ∀ X, X ≠ L ∧ X ≠ R → 0 < buyerUtility f p L - buyerUtility f p X := by
    rintro X ⟨hXL, hXR⟩
    have hXnot : ¬ Env1D.IsMax f (bundleCost c) α X := by
      intro h; rcases honly X h with h' | h' <;> contradiction
    unfold Env1D.IsMax at hXnot
    push Not at hXnot
    obtain ⟨Y, hY⟩ := hXnot
    have := hL Y
    rw [hu, hu, ← sub_div]
    apply div_pos _ hα
    linarith
  obtain ⟨g, hg, hgX⟩ := exists_pos_lower_bound _ _ hothers
  set q := onePriceIncrease p i (g / 2) with hq
  obtain ⟨-, hasc⟩ := hASC
  obtain ⟨T, hTd, hTcond⟩ := hasc p i (g / 2) R hpnn (by linarith) hRd
  have hTL : T = L := by
    by_contra hTL
    have h1 := hTd L
    rw [buyerUtility_raise, buyerUtility_raise, if_neg hiL] at h1
    by_cases hTR : T = R
    · rw [hTR, if_pos hiR] at h1
      have : buyerUtility f p R = buyerUtility f p L := by
        rw [hu, hu, hval]
      linarith
    · have := hgX T ⟨hTL, hTR⟩
      split_ifs at h1 <;> linarith
  subst hTL
  rcases hTcond with hcard | hsub
  · by_cases hsub : T ⊆ R
    · -- containment
      have hne : (R \ T).Nonempty := ⟨i, hi⟩
      unfold pot
      rw [← Finset.sum_sdiff hsub]
      have : 0 < ∑ x ∈ R \ T, rank c x :=
        Finset.sum_pos (fun x _ => one_le_rank c x) hne
      omega
    · -- swap
      obtain ⟨a, haT, haR⟩ : ∃ a, a ∈ T ∧ a ∉ R := by
        by_contra h; push Not at h; exact hsub h
      set D := ((R \ {i}) \ T) ∪ (T \ (R \ {i})) with hD
      have haD : a ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨haT, fun h =>
        haR (Finset.mem_sdiff.mp h).1⟩)
      have hD1 := Finset.card_le_one.mp hcard
      have hRT : R \ T = {i} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hxR, hxT⟩
          by_contra hxi
          have hxD : x ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hxR, by simpa using hxi⟩, hxT⟩)
          have := hD1 x hxD a haD
          rw [this] at hxR; exact haR hxR
        · rintro rfl; exact ⟨hiR, hiL⟩
      have hTR : T \ R = {a} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hxT, hxR⟩
          have hxD : x ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨hxT, fun h => hxR (Finset.mem_sdiff.mp h).1⟩)
          exact hD1 x hxD a haD
        · rintro rfl; exact ⟨haT, haR⟩
      have hcostR : bundleCost c R = ∑ x ∈ R ∩ T, c x + c i := by
        unfold bundleCost
        rw [← Finset.sum_inter_add_sum_sdiff R T, hRT, Finset.sum_singleton]
      have hcostT : bundleCost c T = ∑ x ∈ R ∩ T, c x + c a := by
        unfold bundleCost
        rw [← Finset.sum_inter_add_sum_sdiff T R, hTR, Finset.sum_singleton,
          Finset.inter_comm]
      have hca : c a < c i := by linarith
      have hr := rank_lt c hca
      have hpR : pot c R = ∑ x ∈ R ∩ T, rank c x + rank c i := by
        unfold pot
        rw [← Finset.sum_inter_add_sum_sdiff R T, hRT, Finset.sum_singleton]
      have hpT : pot c T = ∑ x ∈ R ∩ T, rank c x + rank c a := by
        unfold pot
        rw [← Finset.sum_inter_add_sum_sdiff T R, hTR, Finset.sum_singleton,
          Finset.inter_comm]
      omega
  · have hne : (R \ T).Nonempty := ⟨i, hi⟩
    unfold pot
    rw [← Finset.sum_sdiff hsub]
    have : 0 < ∑ x ∈ R \ T, rank c x :=
      Finset.sum_pos (fun x _ => one_le_rank c x) hne
    omega

/-- The bound for generic cost vectors. -/
theorem generic_count {n : ℕ} (f : Valuation n) (hASC : IsASC f) (c : Price n)
    (hc : priceNonnegative c)
    (hG1 : ∀ S T : Bundle n, S ≠ T → bundleCost c S ≠ bundleCost c T)
    (hG2 : ∀ α (S T U : Bundle n), Env1D.IsMax f (bundleCost c) α S → Env1D.IsMax f (bundleCost c) α T →
      Env1D.IsMax f (bundleCost c) α U → S ≠ T → T ≠ U → S ≠ U → False) :
    {α | α ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink f (bundleCost c) α}.ncard ≤ n * (n + 1) / 2 := by
  classical
  set K := {α | α ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink f (bundleCost c) α} with hK
  have hKfin : K.Finite := (kinks_finite f (bundleCost c)).subset (fun t ht => ht.2)
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    apply hG1 {i} {j} (by simpa using hne)
    simp [bundleCost, hij]
  -- the two maximizers at each kink
  have htwo : ∀ α ∈ K, ∃ L R : Bundle n, Env1D.IsMax f (bundleCost c) α L ∧
      Env1D.IsMax f (bundleCost c) α R ∧ f L < f R ∧
      ∀ X, Env1D.IsMax f (bundleCost c) α X → X = L ∨ X = R := by
    rintro α ⟨-, S, T, hS, hT, hne⟩
    have hST : S ≠ T := fun h => hne (by rw [h])
    have honly : ∀ X, Env1D.IsMax f (bundleCost c) α X → X = S ∨ X = T := by
      intro X hX
      by_contra h
      push Not at h
      exact hG2 α S T X hS hT hX hST (Ne.symm h.2) (Ne.symm h.1)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨S, T, hS, hT, h, honly⟩
    · exact ⟨T, S, hT, hS, h, fun X hX => (honly X hX).symm⟩
  choose! Lb Rb hLb hRb hLRb honly using htwo
  have hstep : ∀ α ∈ K, pot c (Lb α) < pot c (Rb α) := fun α hα =>
    pot_step f hASC c hc hα.1.1 (hLb α hα) (hRb α hα) (hLRb α hα) (honly α hα)
  -- chain
  have hchain : ∀ m : ℕ, ∀ α ∈ K, ∀ β ∈ K, α < β → (K ∩ Set.Ioo α β).ncard ≤ m →
      pot c (Rb α) ≤ pot c (Lb β) := by
    intro m
    induction m with
    | zero =>
      intro α hα β hβ hαβ hm
      have hempty : K ∩ Set.Ioo α β = ∅ :=
        (Set.ncard_eq_zero (hKfin.subset Set.inter_subset_left)).mp (by omega)
      by_cases hlt : f (Rb α) < f (Lb β)
      · exfalso
        obtain ⟨γ, h1, h2, hγ⟩ := exists_kink_between' f (bundleCost c) α β (Rb α) (Lb β)
          (hRb α hα) (fun X hX => by
            rcases honly α hα X hX with h | h
            · rw [h]; exact (hLRb α hα).le
            · rw [h])
          (hLb β hβ) (fun X hX => by
            rcases honly β hβ X hX with h | h
            · rw [h]
            · rw [h]; exact (hLRb β hβ).le)
          hαβ hlt
        have : γ ∈ K ∩ Set.Ioo α β :=
          ⟨⟨⟨by linarith [hα.1.1], by linarith [hβ.1.2]⟩, hγ⟩, h1, h2⟩
        rw [hempty] at this; exact this
      · push Not at hlt
        have hle := slope_mono (hRb α hα) (hLb β hβ) hαβ
        have heq : f (Rb α) = f (Lb β) := le_antisymm hle hlt
        have hb := same_line (hRb α hα) (hLb β hβ) heq
        have : Rb α = Lb β := by
          by_contra h; exact hG1 _ _ h hb
        rw [this]
    | succ m ih =>
      intro α hα β hβ hαβ hm
      by_cases hlt : f (Rb α) < f (Lb β)
      · obtain ⟨γ, h1, h2, hγ⟩ := exists_kink_between' f (bundleCost c) α β (Rb α) (Lb β)
          (hRb α hα) (fun X hX => by
            rcases honly α hα X hX with h | h
            · rw [h]; exact (hLRb α hα).le
            · rw [h])
          (hLb β hβ) (fun X hX => by
            rcases honly β hβ X hX with h | h
            · rw [h]
            · rw [h]; exact (hLRb β hβ).le)
          hαβ hlt
        have hγK : γ ∈ K := ⟨⟨by linarith [hα.1.1], by linarith [hβ.1.2]⟩, hγ⟩
        have hfinI : (K ∩ Set.Ioo α β).Finite := hKfin.subset Set.inter_subset_left
        have hss1 : K ∩ Set.Ioo α γ ⊂ K ∩ Set.Ioo α β := by
          rw [Set.ssubset_iff_of_subset]
          · exact ⟨γ, ⟨hγK, h1, h2⟩, fun h => lt_irrefl γ h.2.2⟩
          · rintro x ⟨hxK, hx1, hx2⟩; exact ⟨hxK, hx1, by linarith⟩
        have hss2 : K ∩ Set.Ioo γ β ⊂ K ∩ Set.Ioo α β := by
          rw [Set.ssubset_iff_of_subset]
          · exact ⟨γ, ⟨hγK, h1, h2⟩, fun h => lt_irrefl γ h.2.1⟩
          · rintro x ⟨hxK, hx1, hx2⟩; exact ⟨hxK, by linarith, hx2⟩
        have c1 := Set.ncard_lt_ncard hss1 hfinI
        have c2 := Set.ncard_lt_ncard hss2 hfinI
        have e1 := ih α hα γ hγK h1 (by omega)
        have e2 := ih γ hγK β hβ h2 (by omega)
        have e3 := hstep γ hγK
        omega
      · push Not at hlt
        have hle := slope_mono (hRb α hα) (hLb β hβ) hαβ
        have heq : f (Rb α) = f (Lb β) := le_antisymm hle hlt
        have hb := same_line (hRb α hα) (hLb β hβ) heq
        have : Rb α = Lb β := by
          by_contra h; exact hG1 _ _ h hb
        rw [this]
  have hmono : ∀ α ∈ K, ∀ β ∈ K, α < β → pot c (Rb α) < pot c (Rb β) := by
    intro α hα β hβ hαβ
    have := hchain _ α hα β hβ hαβ le_rfl
    have := hstep β hβ
    omega
  -- injection into [1, N]
  have hcount : K.ncard ≤ (Set.Icc 1 (n * (n + 1) / 2) : Set ℕ).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun α => pot c (Rb α)) _ _ (Set.finite_Icc _ _)
    · intro α hα
      refine ⟨?_, pot_le c hinj _⟩
      have := hstep α hα
      omega
    · intro α hα β hβ h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hmono α hα β hβ hlt; simp only at h; omega
      · have := hmono β hβ α hα hlt; simp only at h; omega
  rw [Set.ncard_eq_toFinset_card' (Set.Icc 1 (n * (n + 1) / 2)), Set.toFinset_Icc,
    Nat.card_Icc] at hcount
  omega

/-- the perturbed cost vector -/
noncomputable def pert {n : ℕ} (c : Price n) (t : ℝ) : Price n := fun i => c i + t ^ (i.val + 1)

theorem cost_pert {n : ℕ} (c : Price n) (t : ℝ) (S : Bundle n) :
    bundleCost (pert c t) S =
      bundleCost c S + ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) * t ^ (i.val + 1) := by
  classical
  unfold bundleCost pert
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have : ∑ x ∈ Finset.univ.filter (fun i => i ∉ S),
      (if x ∈ S then (1 : ℝ) else 0) * t ^ (x.val + 1) = 0 :=
    Finset.sum_eq_zero (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
  rw [this, add_zero]
  exact Finset.sum_congr rfl (fun x hx => by simp [hx])

end T41

open Env1D T41 in
theorem theorem_4_1_aux :
    ∀ {n : ℕ}, 0 < n → ∀ (f : Valuation n) (c : Price n),
      IsSuccessProbability f → IsASC f → priceNonnegative c →
      (criticalValues f c).Finite ∧
        (criticalValues f c).ncard ≤ n * (n + 1) / 2 := by
  classical
  intro n _hn f c _hf hASC hc
  have hcrit : ∀ c' : Price n, criticalValues f c' =
      {α | α ∈ Set.Ioo (0 : ℝ) 1 ∧ IsKink f (bundleCost c') α} := fun c' => rfl
  refine ⟨?_, ?_⟩
  · rw [hcrit]; exact (kinks_finite f (bundleCost c)).subset (fun t ht => ht.2)
  obtain ⟨η, hη, hpers⟩ := kinks_persist f (bundleCost c)
  -- bad parameters
  let Z : Bundle n × Bundle n × Bundle n → Set ℝ := fun x =>
    {t | x.1 ≠ x.2.1 ∧ bundleCost (pert c t) x.1 = bundleCost (pert c t) x.2.1} ∪
    {t | f x.1 ≠ f x.2.1 ∧ f x.2.1 ≠ f x.2.2 ∧ f x.1 ≠ f x.2.2 ∧
      (f x.2.1 - f x.2.2) * bundleCost (pert c t) x.1 +
      (f x.2.2 - f x.1) * bundleCost (pert c t) x.2.1 +
      (f x.1 - f x.2.1) * bundleCost (pert c t) x.2.2 = 0}
  have hZ : ∀ x, (Z x).Finite := by
    rintro ⟨S, T, U⟩
    apply Set.Finite.union
    · by_cases hST : S = T
      · apply Set.Finite.subset Set.finite_empty
        rintro t ⟨h, -⟩; exact absurd hST h
      · obtain ⟨i, hi⟩ : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
          by_contra h
          push Not at h
          apply hST
          ext i
          exact ⟨fun hi => (h i).1 hi, fun hi => (h i).2 hi⟩
        apply Set.Finite.subset (GenericCurve.finite_zeros (bundleCost c S - bundleCost c T)
          (fun i => (if i ∈ S then (1 : ℝ) else 0) - (if i ∈ T then 1 else 0)) ⟨i, by
            rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩)
        rintro t ⟨-, ht⟩
        simp only [Set.mem_setOf_eq]
        rw [cost_pert, cost_pert] at ht
        simp only [sub_mul, Finset.sum_sub_distrib]
        linarith
    · by_cases hdist : f S ≠ f T ∧ f T ≠ f U ∧ f S ≠ f U
      · obtain ⟨h1, h2, h3⟩ := hdist
        by_cases hST : S = T
        · exact absurd (by rw [hST]) h1
        obtain ⟨i, hi⟩ : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
          by_contra h
          push Not at h
          apply hST
          ext i
          exact ⟨fun hi => (h i).1 hi, fun hi => (h i).2 hi⟩
        set k : Fin n → ℝ := fun i => (f T - f U) * (if i ∈ S then 1 else 0) +
          (f U - f S) * (if i ∈ T then 1 else 0) + (f S - f T) * (if i ∈ U then 1 else 0)
          with hk
        have hki : k i ≠ 0 := by
          have a1 : f T - f U ≠ 0 := sub_ne_zero.mpr h2
          have a2 : f U - f S ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
          have a3 : f S - f T ≠ 0 := sub_ne_zero.mpr h1
          rw [hk]
          simp only
          by_cases hU : i ∈ U <;>
            rcases hi with ⟨hiS, hiT⟩ | ⟨hiT, hiS⟩ <;> simp [hiS, hiT, hU] <;>
            first
            | exact a1 | exact a2 | exact a3
            | (intro h; apply a1; linarith)
            | (intro h; apply a2; linarith)
            | (intro h; apply a3; linarith)
        apply Set.Finite.subset (GenericCurve.finite_zeros
          ((f T - f U) * bundleCost c S + (f U - f S) * bundleCost c T +
            (f S - f T) * bundleCost c U) k ⟨i, hki⟩)
        rintro t ⟨-, -, -, ht⟩
        simp only [Set.mem_setOf_eq]
        rw [cost_pert, cost_pert, cost_pert] at ht
        have : ∑ i : Fin n, k i * t ^ (i.val + 1) =
            (f T - f U) * ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) * t ^ (i.val + 1) +
            (f U - f S) * ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * t ^ (i.val + 1) +
            (f S - f T) * ∑ i : Fin n, (if i ∈ U then (1 : ℝ) else 0) * t ^ (i.val + 1) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hk]; ring
        rw [this]
        linarith
      · apply Set.Finite.subset Set.finite_empty
        rintro t ⟨h1, h2, h3, -⟩; exact hdist ⟨h1, h2, h3⟩
  obtain ⟨t, ht0, ht1, htZ⟩ := GenericCurve.exists_avoid Z hZ (min 1 (η / (n + 1)))
    (lt_min one_pos (by positivity))
  have ht1' : t ≤ 1 := le_trans ht1.le (min_le_left _ _)
  have htη : t ≤ η / (n + 1) := le_trans ht1.le (min_le_right _ _)
  set c' := pert c t with hc'
  -- closeness
  have hclose : ∀ X, |bundleCost c' X - bundleCost c X| ≤ η := by
    intro X
    rw [hc', cost_pert]
    simp only [add_sub_cancel_left]
    have hnn : 0 ≤ ∑ i : Fin n, (if i ∈ X then (1 : ℝ) else 0) * t ^ (i.val + 1) :=
      Finset.sum_nonneg (fun i _ => by
        apply mul_nonneg (by split_ifs <;> norm_num) (pow_nonneg ht0.le _))
    rw [abs_of_nonneg hnn]
    calc ∑ i : Fin n, (if i ∈ X then (1 : ℝ) else 0) * t ^ (i.val + 1)
        ≤ ∑ _i : Fin n, t := Finset.sum_le_sum (fun i _ => by
          have hp : t ^ (i.val + 1) ≤ t := pow_le_of_le_one ht0.le ht1' (Nat.succ_ne_zero _)
          split_ifs <;> nlinarith [pow_nonneg ht0.le (i.val + 1)])
      _ = n * t := by simp
      _ ≤ η := by
          rw [le_div_iff₀ (by positivity)] at htη
          nlinarith
  have hc'nn : priceNonnegative c' := fun i => by
    simp only [hc', pert]; exact add_nonneg (hc i) (pow_nonneg ht0.le _)
  have hG1 : ∀ S T : Bundle n, S ≠ T → bundleCost c' S ≠ bundleCost c' T := by
    intro S T hST h
    exact htZ (S, T, T) (Or.inl ⟨hST, h⟩)
  have hG2 : ∀ α (S T U : Bundle n), Env1D.IsMax f (bundleCost c') α S →
      Env1D.IsMax f (bundleCost c') α T → Env1D.IsMax f (bundleCost c') α U →
      S ≠ T → T ≠ U → S ≠ U → False := by
    intro α S T U hS hT hU hST hTU hSU
    have vST : α * f S - bundleCost c' S = α * f T - bundleCost c' T := le_antisymm (hT S) (hS T)
    have vTU : α * f T - bundleCost c' T = α * f U - bundleCost c' U := le_antisymm (hU T) (hT U)
    by_cases e1 : f S = f T
    · exact hG1 S T hST (same_line hS hT e1)
    by_cases e2 : f T = f U
    · exact hG1 T U hTU (same_line hT hU e2)
    by_cases e3 : f S = f U
    · exact hG1 S U hSU (same_line hS hU e3)
    apply htZ (S, T, U)
    right
    refine ⟨e1, e2, e3, ?_⟩
    simp only
    linear_combination (-(f T) + f U) * vST + (f S - f T) * vTU
  have hgen := generic_count f hASC c' hc'nn hG1 hG2
  have hp := hpers (bundleCost c') hclose
  rw [hcrit]
  omega

end DemandTypeContracts


open DemandTypeContracts in
theorem solution :
    ∀ {n : ℕ}, 0 < n → ∀ (f : Valuation n) (c : Price n),
      IsSuccessProbability f → IsASC f → priceNonnegative c →
      (criticalValues f c).Finite ∧
        (criticalValues f c).ncard ≤ n * (n + 1) / 2 :=
  DemandTypeContracts.theorem_4_1_aux
