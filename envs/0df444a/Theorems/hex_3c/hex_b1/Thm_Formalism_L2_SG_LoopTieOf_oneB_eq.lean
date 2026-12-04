-- Prove2me | Theorems.hex_3c.hex_b1.Thm_Formalism_L2_SG_LoopTieOf_oneB_eq
-- name    : Formalism.L2.SG.LoopTieOf.oneB_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:42.252155+00:00
-- url     : https://prove2.me/theorems/3cb1d997-ef79-5b96-97ab-66fa5c5ae731
-- title:
--   Loop Tie Of: one B eq
-- statement:
--   The Loop Tie Of construction uses the one B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L389-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L389-L396

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}

theorem Formalism.L2.SG.LoopTieOf.oneB_eq {large₂ : SizeData₂ D} (C : ℝ) :
    Formalism.MainNotions.BridgeLemma.oneB D large₂ C = LoopsCut.oneT C D.R.k D.R.rS D.R.f large₂.sc.b (X.B.g : ℝ) (GamS D large₂) := by sorry
