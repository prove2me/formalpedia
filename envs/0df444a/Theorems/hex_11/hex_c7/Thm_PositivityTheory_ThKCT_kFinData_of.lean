-- Prove2me | Theorems.hex_11.hex_c7.Thm_PositivityTheory_ThKCT_kFinData_of
-- name    : PositivityTheory.ThKCT.kFinData_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:53:02.701601+00:00
-- url     : https://prove2.me/theorems/11c7077b-c83f-51be-9e63-ff1ca40ce803
-- title:
--   Th KCT: k Fin Data of
-- statement:
--   The Th KCT construction uses the k Fin Data of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinDataOf.lean#L117-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinDataOf.lean#L117-L153

import Definitions.hex_5b.hex_30.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinArch
import Definitions.hex_1c.hex_e0.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinDataOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKOwn.KPol So
open scoped TensorProduct Classical Matrix

theorem PositivityTheory.ThKCT.kFinData_of (hS : StabEx) : KFinData := by sorry
