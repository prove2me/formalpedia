-- Prove2me | Theorems.hex_05.hex_d9.Thm_GlobalTheory_FrameProj_projP_apply
-- name    : GlobalTheory.FrameProj.projP_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:55:43.048808+00:00
-- url     : https://prove2.me/theorems/05d9f81d-9c61-5eb5-a981-c1ba5b882556
-- title:
--   Frame Proj: proj P apply
-- statement:
--   The Frame Proj construction uses the proj P apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalOrthogonalProjCommComplementUnitary.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalOrthogonalProjCommComplementUnitary.lean#L48-L52

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameProj
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)

theorem GlobalTheory.FrameProj.projP_apply (U : Submodule D.host.E (VS D).V) (y : Vp D p) :
    projP Z p U y = ∑ i, (Matrix.mulVec ((gram U)⁻¹.map (D.s.atP p).ιE) (fun j => (locH Z p).h y (baseChange₂ D p (bU U j)))) i •
      baseChange₂ D p (bU U i) := by sorry
