-- Prove2me | Theorems.hex_18.hex_4a.Thm_PositivityTheory_ThKCT_low_of
-- name    : PositivityTheory.ThKCT.low_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:17:29.267969+00:00
-- url     : https://prove2.me/theorems/184a3481-9bd8-57e7-9df6-b62d4d2db68c
-- title:
--   Th KCT: low of
-- statement:
--   The Th KCT construction uses the low of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/SplitLatMap.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/SplitLatMap.lean#L113-L121

import Definitions.hex_93.hex_db.Def_Development_WeilBound_ThetaLifts_SmallCones_WittOf
import Definitions.hex_1f.hex_1e.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneMain
import Definitions.hex_0e.hex_7c.Def_Development_WeilBound_ThetaLifts_SmallCones_SplitLatMap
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr PositivityTheory.ThKG.Tow.Pln
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKCT.low_of : Low := by sorry
