-- Prove2me | Theorems.hex_03.hex_e6.Thm_PositivityTheory_KB_SpectralGap_DesignMultiplication_out_mk
-- name    : PositivityTheory.KB.SpectralGap.DesignMultiplication.out_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:36.067323+00:00
-- url     : https://prove2.me/theorems/03e6ffa9-a1bc-5ae2-a0a9-14ff8a43f53b
-- title:
--   Design Multiplication: out mk
-- statement:
--   The Design Multiplication construction uses the out mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDesign.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDesign.lean#L127-L132

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_5d.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDesign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.DesignMultiplication
open Finset

theorem PositivityTheory.KB.SpectralGap.DesignMultiplication.out_mk {Γ : Type*} [Group Γ] (N H : Subgroup Γ) [N.Normal] (hNH : N ≤ H) (φ : Γ → ℝ)
    (hφ : ∀ h ∈ H, ∀ k, φ (h * k) = φ k) (k : Γ) : φ ((k : Γ ⧸ N).out) = φ k := by sorry
