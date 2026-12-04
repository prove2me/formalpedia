-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.LocalFrameDecomposition.frameLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:35:31.542858+00:00
-- url     : https://prove2.me/submissions/dfabf09a-8ac1-49a4-b823-4bc09e587043

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Definitions.hex_9f.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameSDecomp
import Theorems.hex_74.hex_7d.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_T_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.L2.SG.Pf.RowForm.LocalFrameDecomposition
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.RowForm.LocalFrameDecomposition
theorem _root_.solution (w : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F) :
    PI.SchurPlaces.LeviLA.Frame (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (fun a => rv X.B.I v (X.fR a))
      (rv X.B.I v (X.zR w)) (X.wfr w v) where
  ee := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).ee
  ef := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).ef
  ff := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).ff
  ez := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).ez
  fz := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).fz
  ew := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).ew
  fw := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).fw
  zw := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).zw
  ww := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).ww
  zz := fun h0 =>
    (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).T_ne
      (neg_eq_zero.1 (((Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).zz).symm.trans h0))
  card := by
    have h := (Formalism.L2.SG.RealObj.InfCut.PtRepPf.frU X w v).card
    omega
end Formalism.L2.SG.Pf.RowForm.LocalFrameDecomposition
