-- Prove2me | Theorems.hex_11.hex_e6.Thm_GlobalTheory_NormalCore_ColumnMove_mul_mem_ebox_zero
-- name    : GlobalTheory.NormalCore.ColumnMove.mul_mem_ebox_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:58:46.571569+00:00
-- url     : https://prove2.me/theorems/11e6427e-e310-56cf-90fe-92d93701269d
-- title:
--   Column Move: mul mem ebox zero
-- statement:
--   The Column Move construction uses the mul mem ebox zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L39-L56

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_a6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.ColumnMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.ColumnMove.mul_mem_ebox_zero {n d : ℕ} (ϖ : kˣ) (hϖ : valuation k (ϖ : k) ≤ 1) (j₀ : Fin d)
    (r : Fin n → Fin d → ℕ) (hr : ∀ i j, j ≠ j₀ → r i j ≤ r i j₀) (b : Fin d → k) (hb0 : b j₀ = 0)
    (hb : ∀ j, valuation k (b j) ≤ 1) (δ : Matrix (Fin n) (Fin d) k) (hδ : δ ∈ ebox ϖ 0 r) :
    δ * (1 + rowMat j₀ b) ∈ ebox ϖ 0 r := by sorry
