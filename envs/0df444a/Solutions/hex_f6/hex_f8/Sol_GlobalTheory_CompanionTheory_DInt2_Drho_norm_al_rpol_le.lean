-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.Drho.norm_al_rpol_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:01:41.860818+00:00
-- url     : https://prove2.me/submissions/a82badcc-d60b-4c61-8a34-aed7f211764a

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds
import Theorems.hex_af.hex_73.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_norm_eps
import Theorems.hex_e0.hex_44.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_al_rpol
import Theorems.hex_3d.hex_f8.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_norm_entry_le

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
theorem _root_.solution (c d : Fin 2) (h : M22) : ‖al (rpol c d h)‖ ≤ ‖al h‖ := by
  rw [al_rpol, norm_mul, norm_eps, one_mul]
  exact norm_entry_le c h
end GlobalTheory.CompanionTheory.DInt2.Drho
