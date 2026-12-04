-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.xPr_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:06.210994+00:00
-- url     : https://prove2.me/submissions/8a5ba304-9154-4eb3-ad35-1f33a01697be

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
import Theorems.hex_60.hex_ba.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_frm_one
import Theorems.hex_3b.hex_a6.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_smul___9a4532ceb550
import Theorems.hex_66.hex_42.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sum__143db278d258
import Theorems.hex_f8.hex_63.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_adj_rat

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
variable (u u' : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
theorem _root_.solution (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) :
    Formalism.L2.SG.RealObj.xPr ((ZE X u u' M).map (X.B.I.φ v)) (rl X v M) (Formalism.L2.SG.RealObj.frm X u' 1 v) =
      rv X.B.I v (xPrE X u u' M) := by
  unfold Formalism.L2.SG.RealObj.xPr xPrE
  rw [adj_rat, frm_one, rv_sum']
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [rv_smul'', Formalism.L2.SG.Pf.Level.rv_mulVec, Matrix.map_apply]
end Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
