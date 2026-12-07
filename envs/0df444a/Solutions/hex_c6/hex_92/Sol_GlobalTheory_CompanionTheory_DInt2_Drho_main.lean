-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.Drho.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:39:39.880216+00:00
-- url     : https://prove2.me/submissions/cec5f963-4e24-4e79-98cb-e3a81c2a7651

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds
import Theorems.hex_6b.hex_cc.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_al_ne
import Theorems.hex_cc.hex_ce.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_hasFDerivAt_rho
import Theorems.hex_7a.hex_09.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_hasFDerivAt_tt
import Theorems.hex_84.hex_3a.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_norm_fderiv_rho
import Theorems.hex_02.hex_54.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_norm_fderiv_tt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.Drho
namespace GlobalTheory.CompanionTheory.DInt2.Drho
theorem _root_.solution : ∀ (a b c d : Fin 2) (h : M22), 0 < (Matrix.of h).det →
    DifferentiableAt ℝ (rho c d) h ∧ DifferentiableAt ℝ tt h ∧
      ‖fderiv ℝ (rho c d) h (rpol a b h)‖ ≤ 2 ∧ ‖fderiv ℝ tt h (rpol a b h)‖ ≤ 3 * uu h := by
  intro a b c d h hΔ
  have h0 := al_ne h hΔ
  exact ⟨(hasFDerivAt_rho c d h h0).differentiableAt, (hasFDerivAt_tt h h0).differentiableAt,
    norm_fderiv_rho a b c d h h0, norm_fderiv_tt a b h hΔ⟩
end GlobalTheory.CompanionTheory.DInt2.Drho
