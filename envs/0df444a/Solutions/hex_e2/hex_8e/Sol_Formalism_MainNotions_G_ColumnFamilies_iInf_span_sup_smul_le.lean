-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.iInf_span_sup_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:06:43.926849+00:00
-- url     : https://prove2.me/submissions/9297e4d4-aa02-4317-bc3f-71e668e7ec26

import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {R M X κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] {b : X → M}
    (hb : LinearIndependent R b) (A : κ → Set X) [Nonempty κ] (q : R) :
    (⨅ i, (Submodule.span R (b '' A i) ⊔ q • Submodule.span R (Set.range b))) ≤
      (⨅ i, Submodule.span R (b '' A i)) ⊔ q • Submodule.span R (Set.range b) := by
  classical
  intro G hG
  rw [Submodule.mem_iInf] at hG
  have h1 : ∀ i, ∃ z h : X →₀ R, z ∈ Finsupp.supported R R (A i) ∧
      G = Finsupp.linearCombination R b (z + q • h) := by
    intro i
    obtain ⟨Z, hZ, Y, hY, hsum⟩ := Submodule.mem_sup.1 (hG i)
    obtain ⟨z, hz, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hZ
    obtain ⟨H, hH, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hY
    obtain ⟨h, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hH
    refine ⟨z, h, hz, ?_⟩
    rw [← hsum, map_add, map_smul]
    rfl
  choose z h hz hG' using h1
  obtain ⟨i0⟩ := (inferInstance : Nonempty κ)
  set c : X →₀ R := z i0 + q • h i0 with hc
  have hci : ∀ i, z i + q • h i = c := fun i => hb ((hG' i).symm.trans (hG' i0))
  have hdiv : ∀ x, (¬ ∀ i, x ∈ A i) → ∃ d, c x = q * d := by
    intro x hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨h i x, ?_⟩
    rw [← hci i, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have : z i x = 0 := by
      by_contra hne
      exact hi ((Finsupp.mem_supported R (z i)).1 (hz i) (Finsupp.mem_support_iff.2 hne))
    rw [this, zero_add]
  choose! d hd using hdiv
  have hGc : G = ∑ x ∈ c.support, c x • b x := by
    rw [hG' i0, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [← Finset.sum_filter_add_sum_filter_not c.support (fun x => ∀ i, x ∈ A i)] at hGc
  rw [hGc]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [Submodule.mem_iInf]
    intro i
    refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, ?_, rfl⟩)
    exact (Finset.mem_filter.1 hx).2 i
  · rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨∑ x ∈ c.support.filter (fun x => ¬ ∀ i, x ∈ A i), d x • b x, ?_, ?_⟩
    · exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hd x (Finset.mem_filter.1 hx).2, mul_smul]
end Formalism.MainNotions.G.ColumnFamilies
