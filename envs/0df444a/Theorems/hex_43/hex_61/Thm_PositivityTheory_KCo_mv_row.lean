-- Prove2me | Theorems.hex_43.hex_61.Thm_PositivityTheory_KCo_mv_row
-- name    : PositivityTheory.KCo.mv_row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:17:30.323315+00:00
-- url     : https://prove2.me/theorems/4361aa16-6a3f-55ca-b403-768baa63ee5d
-- title:
--   KCo: mv row
-- statement:
--   The KCo construction uses the mv row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L115-L116

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n d : ℕ} (S : Finset (Fin n)) (i : Fin n)
variable {S i}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.KCo.mv_row (hi : i ∉ S) (x : k) (a : S → k) (Y : Matrix (Fin n) (Fin d) k) (s : S) : mv S i x a Y s = Y s := by sorry
