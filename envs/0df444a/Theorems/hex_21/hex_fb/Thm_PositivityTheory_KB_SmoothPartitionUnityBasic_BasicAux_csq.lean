-- Prove2me | Theorems.hex_21.hex_fb.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_csq
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.csq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:15.328353+00:00
-- url     : https://prove2.me/theorems/21fb8eb9-7818-5595-905f-d2e6506c062a
-- title:
--   Basic Aux: csq
-- statement:
--   The Basic Aux construction uses the csq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L65-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L65-L86

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.csq (A H : Matrix n n ℂ) (hA : A.IsHermitian) (hH : H.PosSemidef) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ x : n → ℂ, |(star x ⬝ᵥ (A *ᵥ x)).re| ≤ δ * (star x ⬝ᵥ (H *ᵥ x)).re) (u v : n → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ v)‖ ^ 2 ≤ δ ^ 2 * (star u ⬝ᵥ (H *ᵥ u)).re * (star v ⬝ᵥ (H *ᵥ v)).re := by sorry
