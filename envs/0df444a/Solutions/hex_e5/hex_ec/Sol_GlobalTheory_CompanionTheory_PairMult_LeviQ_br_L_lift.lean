-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.LeviQ.br_L_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:22.850544+00:00
-- url     : https://prove2.me/submissions/211bc40a-20a6-4b50-9742-7dd3bfadf9c6

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_bd.hex_6d.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_br_lift_lift
import Theorems.hex_f1.hex_02.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_lFq_eq
import Theorems.hex_b4.hex_1b.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_br_dm_lift
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_left
import Theorems.hex_df.hex_43.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_right
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_anti
import Theorems.hex_11.hex_ef.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_lift_dm
import Theorems.hex_d0.hex_77.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_lift_lift
import Theorems.hex_6b.hex_f6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_mul
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_smul_right
import Theorems.hex_89.hex_8f.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_sum_right
import Theorems.hex_42.hex_d0.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_bracket_wedge_formula
import Theorems.hex_41.hex_49.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_a
import Theorems.hex_8e.hex_1d.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.LeviQ
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open GlobalTheory.CompanionTheory.RealMult.TorC (br Dm br_mul br_add_left br_add_right br_smul_right br_sum_right br_anti dm_a dm_c bracket_wedge_formula
  br_lift_dm)
variable (E1 E2 : Fin n → Fin n → Module.End ℂ V)
namespace GlobalTheory.CompanionTheory.PairMult.LeviQ
theorem _root_.solution (s : Bool) (p q : Fin n) (T : Module.End ℂ V) :
    br (lFq E1 E2 s p q) (liftq n T) = liftq n (br (Ts E1 E2 s p q) T) := by
  rw [lFq_eq, br_add_left, br_lift_lift, br_dm_lift, add_zero]
end GlobalTheory.CompanionTheory.PairMult.LeviQ
