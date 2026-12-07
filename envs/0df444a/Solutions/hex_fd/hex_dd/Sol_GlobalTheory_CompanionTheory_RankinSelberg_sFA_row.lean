-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.sFA_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:44:54.003892+00:00
-- url     : https://prove2.me/submissions/d23f529a-8887-4212-8054-13158d5f2088

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergence
import Theorems.hex_66.hex_7d.Thm_GlobalTheory_CompanionTheory_RankinSelberg_sFA_eq
import Theorems.hex_49.hex_d4.Thm_GlobalTheory_CompanionTheory_RankinSelberg_det_inverse_twist_weyl_transpose
import Theorems.hex_13.hex_66.Thm_GlobalTheory_CompanionTheory_RankinSelberg_alg_rotQ
import Theorems.hex_81.hex_aa.Thm_GroundTheory_Automorphic_Adele2_rightTranslate_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open GroundTheory.Automorphic.Adele2
open Ad3 Ad3.R
open scoped NumberField.AdeleRing
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
namespace GlobalTheory.CompanionTheory.RankinSelberg
theorem _root_.solution (Φ : (Fin 2 → 𝔸[ℚ]) → ℂ) (g : G2) (ξ : Fin 2 → ℚ) :
    sFA Φ (Ad3.R.row ξ (inv2 g)) = adelicFourier2 ℚ Φ ((fun i => algebraMap ℚ 𝔸[ℚ] (rotQ ξ i)) ᵥ*
      ((g⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])ᵀ) := by
  rw [sFA_eq, rightTranslate_apply, Ad3.R.row, vecMul_vecMul, det_inverse_twist_weyl_transpose, ← vecMul_vecMul, alg_rotQ]
end GlobalTheory.CompanionTheory.RankinSelberg
