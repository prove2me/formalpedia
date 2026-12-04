-- Prove2me | Theorems.hex_1c.hex_99.Thm_Formalism_L2_SG_Pf_RowForm_LiftCoherence_liftRowCoh_rowOf_eq
-- name    : Formalism.L2.SG.Pf.RowForm.LiftCoherence.liftRowCoh_rowOf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:42:19.727619+00:00
-- url     : https://prove2.me/theorems/1c9986d2-d569-51a3-abe1-a8a344dc31f6
-- title:
--   Lift Coherence: lift Row Coh row Of eq
-- statement:
--   The Lift Coherence construction uses the lift Row Coh row Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/LiftRowCoh.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/LiftRowCoh.lean#L39-L49

import Mathlib
import Definitions.hex_e7.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_Torsor
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_33.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCoh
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
open Formalism.L2.SG.Pf.RowForm.LiftCoherence
variable {X Y u u'}

theorem Formalism.L2.SG.Pf.RowForm.LiftCoherence.liftRowCoh_rowOf_eq {s s' : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')}
    (hl : s'.lam = s.lam) (hl' : s'.lam' = s.lam')
    (hi : iotaOf Y.TR (Y.cs u) (Y.cs u') s' = iotaOf Y.TR (Y.cs u) (Y.cs u') s) :
    (Y.tO u u').rowOf s' = (Y.tO u u').rowOf s := by sorry
