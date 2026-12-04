-- Prove2me | Theorems.hex_1c.hex_7c.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_cs_mem
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cs_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:37:56.663421+00:00
-- url     : https://prove2.me/theorems/1c7cb2c3-1629-5543-af34-87093e382669
-- title:
--   Local Ramified Levi Restriction: cs mem
-- statement:
--   The Local Ramified Levi Restriction construction uses the cs mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L15-L19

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

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cs_mem {H : AddSubgroup V} (ho : IsOpen (H : Set V)) (hc : IsCompact (H : Set V)) (x : V) : cs H x ∈ SB V := by sorry
