-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinTestVector.test_vector_congruence_equivariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:33.597231+00:00
-- url     : https://prove2.me/submissions/304ba1d8-4559-4bf4-8e56-75654bc5bf2b

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
import Theorems.hex_7d.hex_91.Thm_GlobalTheory_CompanionTheory_RankinTestVector_support_of_test_vector
import Theorems.hex_1a.hex_25.Thm_GlobalTheory_CompanionTheory_RankinTestVector_sup_mul
import Theorems.hex_7a.hex_32.Thm_GlobalTheory_CompanionTheory_RankinTestVector_test_vector_congruence_equivariance_support
import Theorems.hex_fb.hex_93.Thm_GlobalTheory_CompanionTheory_RankinTestVector_inv_ball

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinTestVector
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) {μ : Fˣ →* ℂˣ} (hk : unitFiltrationUnits F n ≤ μ.ker)
    {x : GL (Fin 2) F} (hx : x ∈ GLnLocal.integralGL F 2) (hc : x 1 0 ∈ valBall F (n : ℤ))
    {d : Fˣ} (hd : (d : F) = x 1 1) (r : Fin 2 → F) :
    phi0 n μ (r ᵥ* (x : Matrix (Fin 2) (Fin 2) F)) = ((μ d : ℂˣ) : ℂ) * phi0 n μ r := by
  by_cases hr : Sup n r
  · exact test_vector_congruence_equivariance_support hn hk hx hc hd hr
  · have h0 : phi0 n μ r = 0 := by
      by_contra h
      exact hr (support_of_test_vector h)
    rw [h0, mul_zero]
    by_contra h
    apply hr
    have := sup_mul hn (inv_mem hx) (inv_ball hn hx hc) (support_of_test_vector h)
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one] at this
    exact this
end GlobalTheory.CompanionTheory.RankinTestVector
