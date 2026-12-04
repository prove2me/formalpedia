-- Prove2me | Theorems.hex_38.hex_30.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_kil_loc
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.kil_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:31:40.89049+00:00
-- url     : https://prove2.me/theorems/3830b8e0-97b5-54e1-9e63-c523549d49a8
-- title:
--   Local Ramified Levi Restriction: kil loc
-- statement:
--   The Local Ramified Levi Restriction construction uses the kil loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L71-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L71-L92

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.kil_loc (hV : ∀ W ∈ 𝓝 (0 : V), ∃ H : AddSubgroup V, IsOpen (H : Set V) ∧ IsCompact (H : Set V) ∧ (H : Set V) ⊆ W)
    {Z : Submodule ℂ (V → ℂ)} {U : Set V} (h : ∀ x ∈ U, ∃ B ∈ 𝓝 x, Kil Z B) : Kil Z U := by sorry
