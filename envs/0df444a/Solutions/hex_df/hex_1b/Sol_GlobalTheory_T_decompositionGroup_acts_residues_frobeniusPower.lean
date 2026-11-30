-- Prove2me | solution 1 for GlobalTheory.T.decompositionGroup_acts_residues_frobeniusPower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:30.596129+00:00
-- url     : https://prove2.me/submissions/f2b8d434-3d3f-4671-ac7c-b26303c15749

import Mathlib
import Definitions.hex_cf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupActsResiduesFrobeniusPower
import Mathlib
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_9f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupActsResiduesFrobeniusPowerStatement
import Theorems.hex_a9.hex_5a.Thm_GlobalTheory_DecFrobPow_exists_field_cong_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (_h : IsPlaceOver A w),
    ∀ d ∈ Dec (F := E) A, ∀ y : Ω, ∃ K : IntermediateField E Ω, FiniteDimensional E K ∧ y ∈ K ∧
      ∃ j : ℕ, ∀ z ∈ K, A.valuation z ≤ 1 → A.valuation (d z - z ^ (normV w ^ j)) < 1 := by
  first | exact @GlobalTheory.DecFrobPow.exists_field_cong_pow | exact GlobalTheory.DecFrobPow.exists_field_cong_pow | (intros; apply GlobalTheory.DecFrobPow.exists_field_cong_pow <;> assumption)
end _root_.GlobalTheory.T
