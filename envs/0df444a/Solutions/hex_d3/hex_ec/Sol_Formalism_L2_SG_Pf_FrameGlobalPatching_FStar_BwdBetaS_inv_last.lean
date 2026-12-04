-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.inv_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:30:11.179663+00:00
-- url     : https://prove2.me/submissions/c3cd4b08-d3e3-4a5e-8f4a-00db373e8d82

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_47.hex_9d.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_adj_last
import Theorems.hex_f4.hex_54.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_adj_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
open OmP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
theorem _root_.solution (A : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    A⁻¹ (Fin.last r) (Fin.last r) = leadMinorE A r / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, PI.UnitaryGroupMassFormula.BetaLUniq.GN.adj_last, smul_eq_mul, Ring.inverse_eq_inv',
    leadMinorE, dif_pos (Nat.le_succ r)]
  have ecs : (Fin.castLE (Nat.le_succ r) : Fin r → Fin (r + 1)) = Fin.castSucc := funext fun i => Fin.ext rfl
  rw [ecs, div_eq_inv_mul]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
