-- Prove2me | Theorems.hex_3b.hex_be.Thm_CompanionTheory_KM_Cris_limS_id
-- name    : CompanionTheory.KM.Cris.limS_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:18:44.925636+00:00
-- url     : https://prove2.me/theorems/3bbe78c6-b8f2-5730-aba7-9a141006a7a0
-- title:
--   Cris: lim S id
-- statement:
--   The Cris construction uses the lim S id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/KatzMessingTheorem/PullDSchMapId.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/KatzMessingTheorem/PullDSchMapId.lean#L35-L36

import Definitions.hex_3a.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_QFrobEqSchMap
import Definitions.hex_2d.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_PullDSchMapId
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison GlobalTheory.LogCris DividedPowers
open CompanionTheory CompanionTheory.KM CompanionTheory.KM.Cris
variable (l : ℕ) [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O] (ρ : O →+* k)

theorem CompanionTheory.KM.Cris.limS_id (F : B.Fn O) (j : ℕ) : (Wc.pullS l ρ (mapId F) j).lim = LinearMap.id := by sorry
