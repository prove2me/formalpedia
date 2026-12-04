-- Prove2me | Theorems.hex_11.hex_19.Thm_GlobalTheory_BoxMove_boxmove
-- name    : GlobalTheory.BoxMove.boxmove
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:56:54.030489+00:00
-- url     : https://prove2.me/theorems/111943f5-8d3e-5ebf-b3b7-8f24b210d5fd
-- title:
--   Box Move: boxmove
-- statement:
--   The Box Move construction uses the boxmove property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGlBoxTransform.lean#L29-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGlBoxTransform.lean#L29-L64

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGlBoxTransform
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
open GlobalTheory GlobalTheory.BoxMove

theorem GlobalTheory.BoxMove.boxmove (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (ϖ : kˣ) (g : GL (Fin n) k) (h : GL (Fin d) k)
    (hg : ∀ i j, valuation k (g.1 i j) ≤ 1) (hg' : ∀ i j, valuation k ((g⁻¹).1 i j) ≤ 1)
    (hh : ∀ i j, valuation k (h.1 i j) ≤ 1) (hh' : ∀ i j, valuation k ((h⁻¹).1 i j) ≤ 1)
    (C : Matrix (Fin n) (Fin d) k) (N : ℕ) :
    {Y : Matrix (Fin n) (Fin d) k | (g.1)ᵀ * Y * h.1 ∈ box ϖ ((g.1)ᵀ * C * h.1) (fun _ => N)} =
      box ϖ C (fun _ => N) := by sorry
