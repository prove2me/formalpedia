-- Prove2me | Theorems.hex_03.hex_c0.Thm_Formalism_L2_SG_Full_Full_frameTie
-- name    : Formalism.L2.SG.Full.Full.frameTie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:50:17.73126+00:00
-- url     : https://prove2.me/theorems/03c05dd6-be51-55d7-af4d-1e8b0b7e223e
-- title:
--   Full: frame Tie
-- statement:
--   The Full construction uses the frame Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/PoincareConstantEq.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/PoincareConstantEq.lean#L61-L62

import Mathlib
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full.Full
variable {D : D7} {X : HidaSetting D} (Y : Full X)

theorem Formalism.L2.SG.Full.Full.frameTie (u u' : D.what₂.Word) : FrameTie X u u' (X.Fu u) (X.Fu u') := by sorry
