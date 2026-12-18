-- Prove2me | Theorems.hex_0e.hex_2f.Thm_GlobalTheory_NRows_AtPt_lg1_entryPred_and
-- name    : GlobalTheory.NRows.AtPt.lg1_entryPred_and
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T09:18:59.451286+00:00
-- url     : https://prove2.me/theorems/0e2f5517-d613-53d0-924c-33dc7fedc198
-- title:
--   At Pt: lg1 entry Pred and
-- statement:
--   The At Pt construction uses the lg1 entry Pred and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinkedBundlePropertyAfterLargeBaseCoreProperty.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinkedBundlePropertyAfterLargeBaseCoreProperty.lean#L91-L96

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Definitions.hex_e4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsEOfHeq
import Definitions.hex_68.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinkedBundlePropertyAfterLargeBaseCoreProperty
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.AtPt
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.Fc NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {hL : GlobalTheory.Published.LocalLanglandsGL}

theorem GlobalTheory.NRows.AtPt.lg1_entryPred_and {KP : BaseP} {Q Q' : V4.Slot} {Bd : BdT} {Lk : LkT Bd} {E E' : Par → BdP Bd}
    (h : Lg1 KP Q Q' fun U => RowE U Lk E) (h' : Lg1 KP Q Q' fun U => RowE U Lk E') :
    Lg1 KP Q Q' fun U => RowE U Lk fun κ D O c b => E κ D O c b ∧ E' κ D O c b := by sorry
