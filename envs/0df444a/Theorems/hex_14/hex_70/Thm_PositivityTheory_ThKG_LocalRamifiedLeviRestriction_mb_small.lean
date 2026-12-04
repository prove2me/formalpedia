-- Prove2me | Theorems.hex_14.hex_70.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_small
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:31:22.600595+00:00
-- url     : https://prove2.me/theorems/1470f373-6488-51fb-850e-b75ed78e4221
-- title:
--   Local Ramified Levi Restriction: mb small
-- statement:
--   The Local Ramified Levi Restriction construction uses the mb small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L123-L125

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_small {W : Set (Matrix m n k)} (hW : W ∈ 𝓝 (0 : Matrix m n k)) : ∃ c : k, c ≠ 0 ∧ (mb m n c : Set (Matrix m n k)) ⊆ W := by sorry
