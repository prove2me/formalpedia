-- Prove2me | Theorems.hex_32.hex_d4.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_mul
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:46.215691+00:00
-- url     : https://prove2.me/theorems/32d4e0f6-ee5e-59f3-90f5-4b76e5cbf232
-- title:
--   Local Ramified Levi Restriction: mb mul
-- statement:
--   The Local Ramified Levi Restriction construction uses the mb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L137-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L137-L142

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

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_mul {a b : k} {A : Matrix m n k} {B : Matrix n p k} (hA : A ∈ mb m n a) (hB : B ∈ mb n p b) : A * B ∈ mb m p (a * b) := by sorry
