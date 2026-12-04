-- Prove2me | Theorems.hex_1a.hex_17.Thm_Formalism_L2_SG_TermTieOf_toRec_massTerm
-- name    : Formalism.L2.SG.TermTieOf.toRec_massTerm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:16:50.43439+00:00
-- url     : https://prove2.me/theorems/1a17edc7-0bf1-500d-8c50-8f6ba022f221
-- title:
--   Term Tie Of: to Rec mass Term
-- statement:
--   The Term Tie Of construction uses the to Rec mass Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/TermTieOf.lean#L683-L688
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/TermTieOf.lean#L683-L688

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (W : WittDat X) (Y : Formalism.L2.SG.Full.Full X)
variable {W Y}
variable (W Y)
variable {W Y}

theorem Formalism.L2.SG.TermTieOf.toRec_massTerm (hW : WRowIso D) {u u' : D.what₂.Word} (t : RT Y u u') :
    Formalism.L2.SG.PairVal.massTerm (toRec W Y t) = Formalism.L2.SG.PairVal.massTerm t := by sorry
