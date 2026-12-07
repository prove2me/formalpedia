-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSFT.absNorm_idl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:35.33115+00:00
-- url     : https://prove2.me/submissions/079ecbbd-c3f1-4826-bab9-f7f0005217b8

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
import Theorems.hex_35.hex_e6.Thm_GlobalTheory_CompanionTheory_RSFT_coe_absNormUnits
import Theorems.hex_ee.hex_97.Thm_GlobalTheory_CompanionTheory_RSFT_coe_absNormUnits_primeIdealUnit
import Theorems.hex_28.hex_5c.Thm_GlobalTheory_CompanionTheory_RSFT_idl_eq_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSFT
namespace GlobalTheory.CompanionTheory.RSFT
theorem _root_.solution (S : Finset Pl) (N : S → ℤ) :
    ((FractionalIdeal.absNorm ((idl S N : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :
      FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℚ) : ℝ) = ∏ v : S, (pOf v.1 : ℝ) ^ N v := by
  rw [← coe_absNormUnits, idl_eq_prod, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, coe_absNormUnits_primeIdealUnit]
end GlobalTheory.CompanionTheory.RSFT
