-- Prove2me | Theorems.hex_04.hex_95.Thm_Formalism_L2_SG_Pf_Built_isCut0_chiStd
-- name    : Formalism.L2.SG.Pf.Built.isCut0_chiStd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:12.054054+00:00
-- url     : https://prove2.me/theorems/0495e4a3-39d3-5d0d-97bc-51fe0cba33e8
-- title:
--   Built: is Cut0 chi Std
-- statement:
--   The Built construction uses the is Cut0 chi Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BuiltPf.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BuiltPf.lean#L17-L23

import Mathlib
import Definitions.hex_39.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierOf
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_43.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BuiltPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Built
open Formalism.L2.SG.Pf.Carrier
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM

theorem Formalism.L2.SG.Pf.Built.isCut0_chiStd : Formalism.FourierDecayAlt.C6.IsCut0 chiStd := by sorry
