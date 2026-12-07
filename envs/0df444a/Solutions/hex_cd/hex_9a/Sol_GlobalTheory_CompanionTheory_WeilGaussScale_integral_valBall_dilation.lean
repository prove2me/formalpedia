-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilGaussScale.integral_valBall_dilation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:34:50.388218+00:00
-- url     : https://prove2.me/submissions/ee33c4ab-5675-4c80-aeb5-01c8ff6719de

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_93.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScaling
import Theorems.hex_2e.hex_d4.Thm_GlobalTheory_CompanionTheory_WeilGaussScale_mul_mem_valBall_add_ord_iff
import Theorems.hex_ac.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSB_valuativeExtension_of_continuous
import Theorems.hex_e1.hex_1d.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_norm
import Theorems.hex_c8.hex_5c.Thm_GroundTheory_LocalField_integral_comp_mul_left
import Theorems.hex_bf.hex_40.Thm_GroundTheory_LocalField_measurableSet_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilGaussScale
namespace GlobalTheory.CompanionTheory.WeilGaussScale
theorem _root_.solution : ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η => ∀ (t : Eˣ) (n : ℤ),
  ∫ u in (valBall E n : Set E), (χ (Algebra.norm F (t : E) * Algebra.norm F u) : ℂ) ∂muE E χ =
    (((modulus (Algebra.norm F (t : E)) : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ u in (valBall E (n + ord (t : E)) : Set E), (χ (Algebra.norm F u) : ℂ) ∂muE E χ := by
  intro F _ _ _ _ _ _ _ χ hχ hχ1 E _ _ _ _ _ _ _ hfr hcont σ hσ η hη t n
  haveI : Fact (Module.finrank F E = 2) := ⟨hfr⟩
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  haveI : ValuativeExtension F E := GlobalTheory.CompanionTheory.WeilSB.valuativeExtension_of_continuous hcont
  haveI : Algebra.IsSeparable F E := inferInstance
  rw [modulus_norm (K := F) (t : E)]
  set f : E → ℂ := (valBall E (n + ord (t : E)) : Set E).indicator
    (fun u => (χ (Algebra.norm F u) : ℂ)) with hf
  have hsub := integral_comp_mul_left (muE E χ) t.ne_zero f
  have hpt : (fun u => f ((t : E) * u)) = (valBall E n : Set E).indicator
      (fun u => (χ (Algebra.norm F (t : E) * Algebra.norm F u) : ℂ)) := by
    funext u
    by_cases hu : u ∈ (valBall E n : Set E)
    · rw [Set.indicator_of_mem hu, hf, Set.indicator_of_mem
        ((mul_mem_valBall_add_ord_iff t.ne_zero n u).2 hu), map_mul]
    · rw [Set.indicator_of_notMem hu, hf, Set.indicator_of_notMem
        (fun h => hu ((mul_mem_valBall_add_ord_iff t.ne_zero n u).1 h))]
  rw [hpt, integral_indicator (measurableSet_valBall n), hf,
    integral_indicator (measurableSet_valBall _)] at hsub
  rw [hsub, Complex.real_smul]
end GlobalTheory.CompanionTheory.WeilGaussScale
