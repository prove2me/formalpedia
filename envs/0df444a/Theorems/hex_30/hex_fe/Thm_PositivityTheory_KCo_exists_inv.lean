-- Prove2me | Theorems.hex_30.hex_fe.Thm_PositivityTheory_KCo_exists_inv
-- name    : PositivityTheory.KCo.exists_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:56:24.290296+00:00
-- url     : https://prove2.me/theorems/30fe0249-c5bb-530b-be5c-bf3f14a963e4
-- title:
--   KCo: exists inv
-- statement:
--   The KCo construction uses the exists inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L185-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L185-L201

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

theorem PositivityTheory.KCo.exists_inv (hi : i ∉ S) {Φ : Matrix (Fin n) (Fin d) k → ℂ} (hΦ : Φ ∈ SB (Matrix (Fin n) (Fin d) k)) :
    ∃ c : k, c ≠ 0 ∧ ∀ a ∈ bx S c, ∀ Y, Φ (mv S i 1 a Y) = Φ Y := by sorry
