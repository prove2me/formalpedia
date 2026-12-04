-- Prove2me | Theorems.hex_0c.hex_fe.Thm_GlobalTheory_T_diagonal_unit_box_invariant
-- name    : GlobalTheory.T.diagonal_unit_box_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:31:02.310481+00:00
-- url     : https://prove2.me/theorems/0cfeb951-eaa6-5f20-843d-b31af7fc7ffc
-- title:
--   T: diagonal unit box invariant
-- statement:
--   The T construction uses the diagonal unit box invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUnitBoxInvariantStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUnitBoxInvariantStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUnitBoxInvariant
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_31.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUnitBoxInvariantStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diagonal_unit_box_invariant : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (i₀ : Fin n) (j₀ : Fin d) (ϖ u : kˣ) (p₁ p₂ : Matrix (Fin n) (Fin d) k) (N : ℕ), valuation k (u : k) = 1 → (∀ j, p₁ i₀ j = if j = j₀ then 1 else 0) → (∀ i, i ≠ i₀ → p₁ i j₀ = 0) → (∀ i, p₂ i j₀ = 0) → {Y : Matrix (Fin n) (Fin d) k | ((dgl i₀ u).1)ᵀ * Y * (dgl j₀ u⁻¹).1 ∈ box ϖ p₁ (fun _ => N)} = box ϖ p₁ (fun _ => N) ∧ {Y : Matrix (Fin n) (Fin d) k | Y * (dgl j₀ u⁻¹).1 ∈ box ϖ p₂ (fun _ => N)} = box ϖ p₂ (fun _ => N) := by sorry
