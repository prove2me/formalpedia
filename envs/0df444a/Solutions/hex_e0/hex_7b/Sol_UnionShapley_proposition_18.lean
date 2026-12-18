-- Prove2me | solution 1 for UnionShapley.proposition_18
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T09:09:35.247384+00:00
-- url     : https://prove2.me/submissions/f474de72-a0ec-437e-910d-390a22acd6d7

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 18. -/
theorem _root_.solution :
    UniqueValue scaledIntersectionShapley (fun φ =>
      GroupLinearity φ ∧ GroupSymmetry φ ∧ DummifyingPlayer φ ∧
      WeakMonotonicity φ ∧ GroupNullOut φ ∧ SingletonEfficiency φ ∧
      GroupProportionality φ) := by
  have hdiv_res : ∀ (M T : Finset ℕ) (v : Game), T ⊆ M →
      dividend (restrictGame M v) T = dividend v T := by
    intro M T v hTM
    unfold dividend restrictGame
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUM : U ⊆ M := (Finset.mem_powerset.mp hU).trans hTM
    simp [Finset.inter_eq_left.mpr hUM]
  have hpow0 : ∀ (A : Finset ℕ), A.Nonempty → ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card = 0 := by
    intro A hA
    obtain ⟨a, ha⟩ := hA
    have hAeq : A = insert a (A.erase a) := (Finset.insert_erase ha).symm
    have hnot : a ∉ A.erase a := Finset.notMem_erase a A
    rw [hAeq, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun R hR => ?_
        have haR : a ∉ R := fun h => hnot (Finset.mem_powerset.mp hR h)
        rw [Finset.card_insert_of_notMem haR, pow_succ]
        ring
      · intro R₁ hR₁ R₂ hR₂ hEq
        have h1 : a ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
        have h2 : a ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
        have := congrArg (fun X => X.erase a) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro R hR1 hR2
      rw [Finset.mem_image] at hR2
      obtain ⟨R', _, rfl⟩ := hR2
      exact hnot (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))
  have hmob : ∀ (v : Game) (Q : Finset ℕ),
      ∑ T ∈ Q.powerset, dividend v T = v Q := by
    intro v Q
    unfold dividend
    have hswap : ∑ T ∈ Q.powerset, ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * v U =
        ∑ U ∈ Q.powerset, (∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card)) * v U := by
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mem_powerset] at hT
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hUT => ⟨hUT.trans hT, hUT⟩, fun h => h.2⟩
    rw [hswap, Finset.sum_eq_single Q]
    · have hfilt : Q.powerset.filter (fun T => Q ⊆ T) = {Q} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => by subst h; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
      rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
    · intro U hUQ hne
      have hUsub : U ⊆ Q := Finset.mem_powerset.mp hUQ
      have hne' : (Q \ U).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hne (Finset.Subset.antisymm hUsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      have hbij : ∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) =
          ∑ R ∈ (Q \ U).powerset, (-1 : ℝ) ^ R.card := by
        refine Finset.sum_bij (fun T _ => T \ U) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl U)
        · intro T₁ hT₁ T₂ hT₂ hEq
          rw [Finset.mem_filter] at hT₁ hT₂
          calc T₁ = (T₁ \ U) ∪ U := (Finset.sdiff_union_of_subset hT₁.2).symm
            _ = (T₂ \ U) ∪ U := by rw [hEq]
            _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
        · intro R hR
          rw [Finset.mem_powerset] at hR
          refine ⟨R ∪ U, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hUsub, Finset.subset_union_right⟩
          · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hR Finset.sdiff_disjoint)
        · intro T hT
          rw [Finset.mem_filter] at hT
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.2]
      rw [hbij, hpow0 (Q \ U) hne', zero_mul]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl Q)) h
  have hdiv_unam : ∀ (A T : Finset ℕ), A.Nonempty →
      dividend (unanimity A) T = if T = A then 1 else 0 := by
    intro A T hA
    unfold dividend unanimity; dsimp only
    by_cases hAT : A ⊆ T
    · have hfilt : ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * (if A.Nonempty ∧ A ⊆ U then 1 else 0) =
          ∑ U ∈ T.powerset.filter (fun U => A ⊆ U), (-1 : ℝ) ^ (T.card - U.card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hAU : A ⊆ U <;> simp [hA, hAU]
      rw [hfilt]
      by_cases hEq : T = A
      · subst hEq
        have hf1 : T.powerset.filter (fun U => T ⊆ U) = {T} := by
          ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => by subst h; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
        rw [if_pos rfl, hf1, Finset.sum_singleton, Nat.sub_self, pow_zero]
      · rw [if_neg hEq]
        have hne : (T \ A).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact hEq (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hAT)
        have hbij : ∑ U ∈ T.powerset.filter (fun U => A ⊆ U), (-1 : ℝ) ^ (T.card - U.card) =
            ∑ R ∈ (T \ A).powerset, (-1 : ℝ) ^ R.card := by
          refine Finset.sum_bij (fun U _ => T \ U) ?_ ?_ ?_ ?_
          · intro U hU
            rw [Finset.mem_filter, Finset.mem_powerset] at hU
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff (Finset.Subset.refl T) hU.2
          · intro U₁ hU₁ U₂ hU₂ hEq'
            rw [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
            calc U₁ = T \ (T \ U₁) := (Finset.sdiff_sdiff_eq_self hU₁.1).symm
              _ = T \ (T \ U₂) := by rw [hEq']
              _ = U₂ := Finset.sdiff_sdiff_eq_self hU₂.1
          · intro R hR
            rw [Finset.mem_powerset] at hR
            refine ⟨T \ R, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powerset]
              refine ⟨Finset.sdiff_subset, fun a ha => Finset.mem_sdiff.mpr ⟨hAT ha, fun haR => (Finset.mem_sdiff.mp (hR haR)).2 ha⟩⟩
            · exact Finset.sdiff_sdiff_eq_self (hR.trans Finset.sdiff_subset)
          · intro U hU
            rw [Finset.mem_filter, Finset.mem_powerset] at hU
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.1]
        rw [hbij, hpow0 (T \ A) hne]
    · have hne : T ≠ A := fun h => hAT (h ▸ Finset.Subset.refl A)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun U hU => ?_
      have hUT : U ⊆ T := Finset.mem_powerset.mp hU
      have hnot : ¬ A ⊆ U := fun h => hAT (h.trans hUT)
      simp [hnot]
  have hdiv_dummy : ∀ (N : Finset ℕ) (v : Game) (i : ℕ) (T : Finset ℕ),
      IsDummyPlayer N v i → T ⊆ N → i ∈ T → T ≠ {i} → dividend v T = 0 := by
    intro N v i T ⟨hiN, hdom⟩ hTN hiT hTne
    have hTe_ne : (T.erase i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hTne
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hxi
        have : x ∈ T.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
        rw [hemp] at this
        exact Finset.notMem_empty x this
      · intro hx; exact hx ▸ hiT
    unfold dividend
    have hTeq : T = insert i (T.erase i) := (Finset.insert_erase hiT).symm
    have hnot : i ∉ T.erase i := Finset.notMem_erase i T
    conv_lhs => rw [hTeq, Finset.powerset_insert]
    rw [Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        have hstep : ∀ U ∈ (T.erase i).powerset,
            (-1 : ℝ) ^ (T.card - U.card) * v U +
            (-1 : ℝ) ^ (T.card - (insert i U).card) * v (insert i U) =
            (-1 : ℝ) ^ ((T.erase i).card - U.card) * v {i} := by
          intro U hU
          have hUsub : U ⊆ T.erase i := Finset.mem_powerset.mp hU
          have hiU : i ∉ U := fun h => hnot (hUsub h)
          have hUsubN : U ⊆ N.erase i := hUsub.trans (Finset.erase_subset_erase i hTN)
          have hcardT : T.card = (T.erase i).card + 1 := (Finset.card_erase_add_one hiT).symm
          have hcardU : (insert i U).card = U.card + 1 := Finset.card_insert_of_notMem hiU
          have hle : U.card ≤ (T.erase i).card := Finset.card_le_card hUsub
          rw [hdom U hUsubN, hcardT, hcardU]
          have hsub1 : (T.erase i).card + 1 - U.card = ((T.erase i).card - U.card) + 1 := by omega
          have hsub2 : (T.erase i).card + 1 - (U.card + 1) = (T.erase i).card - U.card := by omega
          rw [hsub1, hsub2, pow_succ]
          ring
        simp_rw [← hTeq]; rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
        have hbij : ∑ U ∈ (T.erase i).powerset, (-1 : ℝ) ^ ((T.erase i).card - U.card) =
            ∑ R ∈ (T.erase i).powerset, (-1 : ℝ) ^ R.card := by
          refine Finset.sum_bij (fun U _ => (T.erase i) \ U) ?_ ?_ ?_ ?_
          · intro U _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
          · intro U₁ hU₁ U₂ hU₂ hEq
            calc U₁ = (T.erase i) \ ((T.erase i) \ U₁) := (Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU₁)).symm
              _ = (T.erase i) \ ((T.erase i) \ U₂) := by rw [hEq]
              _ = U₂ := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU₂)
          · intro R hR
            exact ⟨(T.erase i) \ R, Finset.mem_powerset.mpr Finset.sdiff_subset,
                   Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hR)⟩
          · intro U hU
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hU)]
        rw [hbij, hpow0 (T.erase i) hTe_ne, zero_mul]
      · intro R₁ hR₁ R₂ hR₂ hEq
        have h1 : i ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
        have h2 : i ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
        have := congrArg (fun X => X.erase i) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro R hR1 hR2
      rw [Finset.mem_image] at hR2
      obtain ⟨R', _, rfl⟩ := hR2
      exact hnot (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self i R'))
  have hdiv_null : ∀ (N : Finset ℕ) (v : Game) (i : ℕ) (T : Finset ℕ),
      IsNullPlayer N v i → T ⊆ N → i ∈ T → dividend v T = 0 := by
    intro N v i T ⟨hiN, hnull⟩ hTN hiT
    have hvi : v {i} = 0 := by
      have h0 := hnull ∅ (Finset.empty_subset _)
      simpa [v.empty_worth] using h0
    by_cases hT : T = {i}
    · subst hT
      unfold dividend
      have hp : ({i} : Finset ℕ).powerset = {∅, {i}} := by ext X; simp [Finset.subset_singleton_iff]
      rw [hp, Finset.sum_pair (by simp)]
      simp [v.empty_worth, hvi]
    · exact hdiv_dummy N v i T ⟨hiN, fun U hU => by rw [hnull U hU, hvi, add_zero]⟩ hTN hiT hT
  have hdiv_perm : ∀ (π : Equiv.Perm ℕ) (v : Game) (T : Finset ℕ),
      dividend (permGame π v) (T.map π.toEmbedding) = dividend v T := by
    intro π v T
    unfold dividend permGame; dsimp only
    refine Finset.sum_bij (fun U _ => U.map π.symm.toEmbedding) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_powerset] at hU ⊢
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨y, hyU, rfl⟩ := hx
      have hyT := hU hyU
      rw [Finset.mem_map] at hyT
      obtain ⟨z, hzT, rfl⟩ := hyT
      simpa using hzT
    · intro U₁ _ U₂ _ hEq
      have := congrArg (fun X => X.map π.toEmbedding) hEq
      simpa [Finset.map_map] using this
    · intro W hW
      rw [Finset.mem_powerset] at hW
      refine ⟨W.map π.toEmbedding, Finset.mem_powerset.mpr (Finset.map_subset_map.mpr hW), ?_⟩
      ext x; simp [Finset.mem_map]
    · intro U _
      simp [Finset.card_map]
  have his_eq : ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ),
      intersectionShapley N v S =
      ∑ T ∈ N.powerset.filter (fun T => S ⊆ T), dividend v T / (T.card : ℝ) := by
    intro N v S
    unfold intersectionShapley GroupValue.ofFormula; dsimp only
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [hdiv_res N T v (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
  have hsc_eq : ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ),
      scaledIntersectionShapley N v S =
      (S.card : ℝ) * ∑ T ∈ N.powerset.filter (fun T => S ⊆ T), dividend v T / (T.card : ℝ) := by
    intro N v S
    unfold scaledIntersectionShapley GroupValue.ofFormula; dsimp only
    rw [← intersectionShapley.is_local N v S, his_eq]
  have hsc_axioms :
      GroupLinearity scaledIntersectionShapley ∧ GroupSymmetry scaledIntersectionShapley ∧
      DummifyingPlayer scaledIntersectionShapley ∧ WeakMonotonicity scaledIntersectionShapley ∧
      GroupNullOut scaledIntersectionShapley ∧ SingletonEfficiency scaledIntersectionShapley ∧
      GroupProportionality scaledIntersectionShapley := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro N v w c S _ _
      rw [hsc_eq, hsc_eq, hsc_eq, hsc_eq]
      constructor
      · rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun T _ => ?_
        have : dividend (addGame v w) T = dividend v T + dividend w T := by
          unfold dividend addGame; dsimp only
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [this, add_div]
      · rw [← mul_assoc, mul_comm (c : ℝ) (S.card : ℝ), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        have : dividend (smulGame c v) T = c * dividend v T := by
          unfold dividend smulGame; dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => by ring
        rw [this, mul_div_assoc]
    · intro N v π hN S _ _
      rw [hsc_eq, hsc_eq, Finset.card_map]
      congr 1
      refine Finset.sum_bij (fun T _ => T.map π.toEmbedding) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        refine ⟨?_, Finset.map_subset_map.mpr hT.2⟩
        rw [← hN]; exact Finset.map_subset_map.mpr hT.1
      · intro T₁ _ T₂ _ hEq
        have := congrArg (fun X => X.map π.symm.toEmbedding) hEq
        simpa [Finset.map_map] using this
      · intro U hU
        rw [Finset.mem_filter, Finset.mem_powerset] at hU
        refine ⟨U.map π.symm.toEmbedding, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · intro x hx
            rw [Finset.mem_map] at hx
            obtain ⟨y, hyU, rfl⟩ := hx
            have hyN : y ∈ N.map π.toEmbedding := hN.symm ▸ hU.1 hyU
            rw [Finset.mem_map] at hyN
            obtain ⟨z, hzN, rfl⟩ := hyN
            simpa using hzN
          · intro x hxS
            rw [Finset.mem_map]
            exact ⟨π x, hU.2 (Finset.mem_map.mpr ⟨x, hxS, rfl⟩), by simp⟩
        · ext x; simp
      · intro T _; rw [hdiv_perm, Finset.card_map]
    · intro N v i hdom
      constructor
      · rw [hsc_eq]; simp only [Finset.card_singleton, Nat.cast_one, one_mul]
        rw [Finset.sum_eq_single {i}]
        · have hdiv1 : dividend v {i} = v {i} := by
            unfold dividend
            have hp : ({i} : Finset ℕ).powerset = {∅, {i}} := by ext X; simp [Finset.subset_singleton_iff]
            rw [hp, Finset.sum_pair (by simp)]; simp [v.empty_worth]
          simp [hdiv1]
        · intro T hT hTne
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          rw [hdiv_dummy N v i T hdom hT.1 (Finset.singleton_subset_iff.mp hT.2) hTne, zero_div]
        · intro h; exfalso; apply h
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.singleton_subset_iff.mpr hdom.1, Finset.Subset.refl _⟩
      · intro S hS hSne
        rw [hsc_eq]
        have hzero : ∑ T ∈ N.powerset.filter (fun T => insert i S ⊆ T), dividend v T / (T.card : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun T hT => ?_
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          have hiT : i ∈ T := hT.2 (Finset.mem_insert_self i S)
          have hTne : T ≠ {i} := by
            obtain ⟨s, hs⟩ := hSne
            intro hEq
            have hsT : s ∈ T := hT.2 (Finset.mem_insert_of_mem hs)
            rw [hEq, Finset.mem_singleton] at hsT
            exact (Finset.mem_erase.mp (hS hs)).1 hsT
          rw [hdiv_dummy N v i T hdom hT.1 hiT hTne, zero_div]
        rw [hzero, mul_zero]
    · intro N v S _ _ hpos
      rw [hsc_eq]
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun T hT => ?_)
      exact div_nonneg (hpos T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)) (Nat.cast_nonneg _)
    · intro N v i S hnull hS _
      rw [hsc_eq, hsc_eq]
      congr 1
      have hsub : (N.erase i).powerset.filter (fun T => S ⊆ T) ⊆ N.powerset.filter (fun T => S ⊆ T) := by
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact ⟨hT.1.trans (Finset.erase_subset i N), hT.2⟩
      have hsum_res : ∑ T ∈ (N.erase i).powerset.filter (fun T => S ⊆ T), dividend (restrictGame (N.erase i) v) T / (T.card : ℝ) =
          ∑ T ∈ (N.erase i).powerset.filter (fun T => S ⊆ T), dividend v T / (T.card : ℝ) :=
        Finset.sum_congr rfl fun T hT => by rw [hdiv_res (N.erase i) T v (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
      rw [hsum_res]
      symm
      refine Finset.sum_subset hsub fun T hT hnot => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hiT : i ∈ T := by
        by_contra hi
        apply hnot
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_erase.mpr ⟨hT.1, hi⟩, hT.2⟩
      rw [hdiv_null N v i T hnull hT.1 hiT, zero_div]
    · intro N v
      simp_rw [hsc_eq, Finset.card_singleton, Nat.cast_one, one_mul]
      have h1 : ∀ i ∈ N, ∑ T ∈ N.powerset.filter (fun T => {i} ⊆ T), dividend v T / (T.card : ℝ) =
          ∑ T ∈ N.powerset.filter (fun T => i ∈ T), dividend v T / (T.card : ℝ) := by
        intro i _; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext T; simp [Finset.singleton_subset_iff]
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have h2 : ∀ T ∈ N.powerset,
          (∑ i ∈ N, if i ∈ T then dividend v T / (T.card : ℝ) else 0) = dividend v T := by
        intro T hT
        have hTN : T ⊆ N := Finset.mem_powerset.mp hT
        rw [← Finset.sum_filter]
        have hfilt : N.filter (fun i => i ∈ T) = T := by
          ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTN h, h⟩⟩
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        by_cases hTe : T = ∅
        · subst hTe; simp [dividend, v.empty_worth]
        · have hpos : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hTe))
          rw [mul_div_cancel₀ _ hpos]
      rw [Finset.sum_congr rfl h2, hmob v N]
    · intro N hNne S T hSN hTN hSne hTne
      rw [hsc_eq, hsc_eq]
      have hsum : ∀ R : Finset ℕ, R ⊆ N →
          ∑ U ∈ N.powerset.filter (fun U => R ⊆ U), dividend (unanimity N) U / (U.card : ℝ) =
          1 / (N.card : ℝ) := by
        intro R hRN
        rw [Finset.sum_eq_single N]
        · rw [hdiv_unam N N hNne, if_pos rfl]
        · intro U _ hUN; rw [hdiv_unam N U hNne, if_neg hUN, zero_div]
        · intro h; exfalso; apply h; rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨Finset.Subset.refl N, hRN⟩
      rw [hsum S hSN, hsum T hTN]
      have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hSne)
      have hT0 : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hTne)
      rw [mul_div_cancel_left₀ _ hS0, mul_div_cancel_left₀ _ hT0]
  refine ⟨hsc_axioms, ?_⟩
  intro φ ⟨hlin, hsym, hdum, _, hnout, heff, hprop⟩
  have hlin_rep : ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
      φ N v S = ∑ T ∈ N.powerset.filter Finset.Nonempty, φ N (unanimity T) S * dividend v T := by
    intro N v S hSN hSne
    let linGame : Finset (Finset ℕ) → Game := fun F =>
      ⟨fun Q => ∑ T ∈ F, dividend v T * unanimity T Q, by simp [unanimity, Finset.nonempty_iff_ne_empty]⟩
    have hzero : φ N zeroGame S = 0 := by
      have hz := (hlin N zeroGame zeroGame 0 S hSN hSne).2
      have hsm : smulGame 0 zeroGame = zeroGame := by simp [smulGame, zeroGame]
      rw [hsm, zero_mul] at hz; exact hz
    have hphi_lin : ∀ F : Finset (Finset ℕ),
        φ N (linGame F) S = ∑ T ∈ F, φ N (unanimity T) S * dividend v T := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        have : linGame ∅ = zeroGame := by simp [linGame, zeroGame]
        rw [this, hzero, Finset.sum_empty]
      | insert a F ha ih =>
        have hEq : linGame (insert a F) = addGame (smulGame (dividend v a) (unanimity a)) (linGame F) := by
          simp only [linGame, addGame, smulGame, Game.mk.injEq]
          funext Q; rw [Finset.sum_insert ha]
        rw [hEq, (hlin N _ _ 1 S hSN hSne).1, (hlin N _ (unanimity a) (dividend v a) S hSN hSne).2,
            ih, Finset.sum_insert ha]
        ring
    have hres_eq : restrictGame N v = restrictGame N (linGame (N.powerset.filter Finset.Nonempty)) := by
      simp only [restrictGame, linGame, Game.mk.injEq]
      funext Q
      have hQN : Q ∩ N ⊆ N := Finset.inter_subset_right
      calc v (Q ∩ N) = ∑ T ∈ (Q ∩ N).powerset, dividend v T := (hmob v (Q ∩ N)).symm
        _ = ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T * unanimity T (Q ∩ N) := by
          unfold unanimity; dsimp only
          have hsub : (Q ∩ N).powerset.filter Finset.Nonempty ⊆ N.powerset.filter Finset.Nonempty := by
            intro T hT; rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
            exact ⟨hT.1.trans hQN, hT.2⟩
          rw [← Finset.sum_subset (Finset.filter_subset Finset.Nonempty (Q ∩ N).powerset)]
          · calc ∑ T ∈ (Q ∩ N).powerset.filter Finset.Nonempty, dividend v T
                = ∑ T ∈ (Q ∩ N).powerset.filter Finset.Nonempty, dividend v T * (if T.Nonempty ∧ T ⊆ Q ∩ N then 1 else 0) := by
                  refine Finset.sum_congr rfl fun T hT => ?_
                  rw [Finset.mem_filter, Finset.mem_powerset] at hT
                  simp [hT.1, hT.2]
              _ = ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T * (if T.Nonempty ∧ T ⊆ Q ∩ N then 1 else 0) := by
                  refine Finset.sum_subset hsub fun T hT hnot => ?_
                  rw [Finset.mem_filter, Finset.mem_powerset] at hT
                  have hnotQ : ¬ T ⊆ Q ∩ N := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hT.2⟩)
                  simp [hnotQ]
          · intro T hT hnot
            have : T = ∅ := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨hT, Finset.nonempty_iff_ne_empty.mpr hne⟩)
            subst this; simp [dividend, v.empty_worth]
    rw [φ.is_local N v S, hres_eq, ← φ.is_local N _ S, hphi_lin]
  have hunam_null : ∀ (M T : Finset ℕ) (j : ℕ), T ⊆ M → j ∈ M → j ∉ T →
      IsNullPlayer M (unanimity T) j := by
    intro M T j _ hjM hjT
    refine ⟨hjM, fun U _ => ?_⟩
    unfold unanimity; dsimp only
    have hiff : T ⊆ insert j U ↔ T ⊆ U := by
      constructor
      · intro h x hx
        rcases Finset.mem_insert.mp (h hx) with rfl | hxU
        · exact absurd hx hjT
        · exact hxU
      · intro h x hx; exact Finset.mem_insert_of_mem (h hx)
    simp [hiff]
  have hunam_nout : ∀ (k : ℕ) (M T R : Finset ℕ),
      (M \ T).card = k → T ⊆ M → R ⊆ T → R.Nonempty →
      φ M (unanimity T) R = φ T (unanimity T) R := by
    intro k
    induction k with
    | zero =>
      intro M T R hk hTM _ _
      have hEq : M = T := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)) hTM
      subst hEq; rfl
    | succ k ih =>
      intro M T R hk hTM hRT hRne
      have hne : (M \ T).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      rw [Finset.mem_sdiff] at hj
      have hnull := hunam_null M T j hTM hj.1 hj.2
      have hRsub : R ⊆ M.erase j := Finset.subset_erase.mpr ⟨hRT.trans hTM, fun hjR => hj.2 (hRT hjR)⟩
      have hstep := hnout M (unanimity T) j R hnull hRsub hRne
      rw [hstep, ← φ.is_local (M.erase j) (unanimity T) R]
      have hTsub : T ⊆ M.erase j := Finset.subset_erase.mpr ⟨hTM, hj.2⟩
      have hcard : ((M.erase j) \ T).card = k := by
        have hEq : (M.erase j) \ T = (M \ T).erase j := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hj), hk]
        omega
      exact ih (M.erase j) T R hcard hTsub hRT hRne
  have hunam_val : ∀ (N T S : Finset ℕ), T ⊆ N → T.Nonempty → S ⊆ N → S.Nonempty →
      φ N (unanimity T) S = if S ⊆ T then (S.card : ℝ) / (T.card : ℝ) else 0 := by
    intro N T S hTN hTne hSN hSne
    by_cases hST : S ⊆ T
    · rw [if_pos hST, hunam_nout (N \ T).card N T S rfl hTN hST hSne]
      have hsing : ∀ i ∈ T, φ T (unanimity T) {i} = 1 / (T.card : ℝ) := by
        intro i hi
        have heq_ij : ∀ j ∈ T, φ T (unanimity T) {j} = φ T (unanimity T) {i} := by
          intro j hj
          let π := Equiv.swap j i
          have hTmap : T.map π.toEmbedding = T := by
            ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨y, hy, rfl⟩
              by_cases h1 : y = j
              · subst h1; simpa [π] using hi
              · by_cases h2 : y = i
                · subst h2; simpa [π] using hj
                · simpa [π, Equiv.swap_apply_of_ne_of_ne h1 h2] using hy
            · intro hx
              refine ⟨π x, ?_, by simp [π]⟩
              by_cases h1 : x = j
              · subst h1; simpa [π] using hi
              · by_cases h2 : x = i
                · subst h2; simpa [π] using hj
                · simpa [π, Equiv.swap_apply_of_ne_of_ne h1 h2] using hx
          have hperm : permGame π (unanimity T) = unanimity T := by
            simp only [permGame, unanimity, Game.mk.injEq]
            funext Q
            have hiff : T ⊆ Q.map π.symm.toEmbedding ↔ T ⊆ Q := by
              constructor
              · intro h x hx
                have hpx : π x ∈ T := by
                  have : π x ∈ T.map π.toEmbedding := Finset.mem_map.mpr ⟨x, hx, rfl⟩
                  rwa [hTmap] at this
                have := h hpx
                rw [Finset.mem_map] at this
                obtain ⟨y, hyQ, hyEq⟩ := this
                have : x = y := by
                  have := congrArg π hyEq
                  simpa [π] using this.symm
                exact this ▸ hyQ
              · intro h x hx
                rw [Finset.mem_map]
                have hpx : π x ∈ T := by
                  have : π x ∈ T.map π.toEmbedding := Finset.mem_map.mpr ⟨x, hx, rfl⟩
                  rwa [hTmap] at this
                exact ⟨π x, h hpx, by simp [π]⟩
            simp [hiff]
          have hs := hsym T (unanimity T) π hTmap {j} (Finset.singleton_subset_iff.mpr hj) (Finset.singleton_nonempty j)
          rw [hperm] at hs
          simpa [π] using hs
        have hsum := heff T (unanimity T)
        rw [Finset.sum_congr rfl heq_ij, Finset.sum_const, nsmul_eq_mul] at hsum
        have hun : unanimity T T = 1 := by simp [unanimity, hTne]
        rw [hun] at hsum
        have hpos : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hTne)
        field_simp [hpos]
        linarith
      obtain ⟨i, hiS⟩ := hSne
      have hiT : i ∈ T := hST hiS
      have hp := hprop T hTne S {i} hST (Finset.singleton_subset_iff.mpr hiT) ⟨i, hiS⟩ (Finset.singleton_nonempty i)
      rw [hsing i hiT] at hp
      simp only [Finset.card_singleton, Nat.cast_one, div_one] at hp
      have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i, hiS⟩)
      have hT0 : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hTne)
      field_simp [hS0, hT0] at hp ⊢
      linarith
    · rw [if_neg hST]
      have hex : ∃ i ∈ S, i ∉ T := by
        by_contra h; push Not at h; exact hST h
      obtain ⟨i, hiS, hiT⟩ := hex
      have hnull := hunam_null N T i hTN (hSN hiS) hiT
      have hvi : unanimity T {i} = 0 := by
        unfold unanimity; dsimp only
        have : ¬ T ⊆ {i} := fun h => by
          obtain ⟨t, ht⟩ := hTne
          have hti : t = i := Finset.mem_singleton.mp (h ht)
          exact hiT (hti ▸ ht)
        simp [this]
      have hdom : IsDummyPlayer N (unanimity T) i :=
        ⟨hnull.1, fun U hU => by rw [hnull.2 U hU, hvi, add_zero]⟩
      by_cases hSi : S = {i}
      · subst hSi; rw [(hdum N (unanimity T) i hdom).1, hvi]
      · have hSe_ne : (S.erase i).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          apply hSi
          ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hx; by_contra hxi
            have : x ∈ S.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
            rw [hemp] at this; exact Finset.notMem_empty x this
          · intro hx; exact hx ▸ hiS
        have hSe_sub : S.erase i ⊆ N.erase i := Finset.erase_subset_erase i hSN
        rw [← Finset.insert_erase hiS, (hdum N (unanimity T) i hdom).2 (S.erase i) hSe_sub hSe_ne]
  intro N v S hSN hSne
  rw [hlin_rep N v S hSN hSne, hsc_eq N v S, Finset.mul_sum]
  have h1 : ∀ T ∈ N.powerset.filter Finset.Nonempty,
      φ N (unanimity T) S * dividend v T =
      if S ⊆ T then (S.card : ℝ) * (dividend v T / (T.card : ℝ)) else 0 := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [hunam_val N T S hT.1 hT.2 hSN hSne]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hTN, _⟩, hST⟩; exact ⟨hTN, hST⟩
  · rintro ⟨hTN, hST⟩; exact ⟨⟨hTN, hSne.mono hST⟩, hST⟩

end UnionShapley

