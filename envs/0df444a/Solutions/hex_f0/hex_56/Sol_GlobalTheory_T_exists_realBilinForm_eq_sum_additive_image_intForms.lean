-- Prove2me | solution 1 for GlobalTheory.T.exists_realBilinForm_eq_sum_additive_image_intForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:45.784613+00:00
-- url     : https://prove2.me/submissions/ce698b64-9a0f-4b6b-9bc5-1ea571d73726

import Mathlib
import Definitions.hex_3c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealBilinFormEqSumAdditiveImageIntForms
import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_fb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealBilinFormEqSumAdditiveImageIntFormsStatement
import Theorems.hex_e2.hex_d5.Thm_GlobalTheory_PolFan_exists_sum_toReal_additive_images


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] (B : L →ₗ[ℤ] L →ₗ[ℤ] ℝ), ∃ (n : ℕ) (w : Fin n → ℝ) (Q : Fin n → LinearMap.BilinForm ℤ L), B = ∑ j, w j • toReal (Q j) ∧ ∀ j, ∃ g : ℝ →+ ℝ, ∀ y z, (Q j y z : ℝ) = g (B y z) := by
  first | exact @GlobalTheory.PolFan.exists_sum_toReal_additive_images | exact GlobalTheory.PolFan.exists_sum_toReal_additive_images | (intros; apply GlobalTheory.PolFan.exists_sum_toReal_additive_images <;> assumption)
end _root_.GlobalTheory.T
