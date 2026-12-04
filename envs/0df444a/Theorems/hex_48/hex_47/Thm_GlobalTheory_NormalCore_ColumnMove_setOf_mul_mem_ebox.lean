-- Prove2me | Theorems.hex_48.hex_47.Thm_GlobalTheory_NormalCore_ColumnMove_setOf_mul_mem_ebox
-- name    : GlobalTheory.NormalCore.ColumnMove.setOf_mul_mem_ebox
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:57:40.85217+00:00
-- url     : https://prove2.me/theorems/48477ced-4e0a-55cd-994f-bfc90e97a221
-- title:
--   Column Move: set Of mul mem ebox
-- statement:
--   The Column Move construction uses the set Of mul mem ebox property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L58-L73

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

theorem GlobalTheory.NormalCore.ColumnMove.setOf_mul_mem_ebox {n d : ℕ} (ϖ : kˣ) (hϖ : valuation k (ϖ : k) ≤ 1) (j₀ : Fin d)
    (r : Fin n → Fin d → ℕ) (hr : ∀ i j, j ≠ j₀ → r i j ≤ r i j₀) (a : Fin d → k) (ha0 : a j₀ = 0)
    (ha : ∀ j, valuation k (a j) ≤ 1) (C P : Matrix (Fin n) (Fin d) k)
    (hCP : C * (1 + rowMat j₀ (-a)) = P) :
    {Y : Matrix (Fin n) (Fin d) k | Y * (1 + rowMat j₀ (-a)) ∈ ebox ϖ P r} = ebox ϖ C r := by sorry
