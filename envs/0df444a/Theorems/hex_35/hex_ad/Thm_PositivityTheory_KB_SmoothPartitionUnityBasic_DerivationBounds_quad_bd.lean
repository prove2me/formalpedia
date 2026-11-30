-- Prove2me | Theorems.hex_35.hex_ad.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_DerivationBounds_quad_bd
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.DerivationBounds.quad_bd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:12.544513+00:00
-- url     : https://prove2.me/theorems/35ad9b0a-d4af-49be-accc-20d35def6bfb
-- title:
--   Derivation Bounds: quad bd
-- statement:
--   The Derivation Bounds construction uses the quad bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/QuadBd.lean#L7-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/QuadBd.lean#L7-L31

import Mathlib
import Definitions.hex_54.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_QuadBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.DerivationBounds

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.DerivationBounds.quad_bd (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) (M : ℝ) (hM : 0 ≤ M) (hV : ∀ a b, ‖V a b‖ ≤ M)
    (y : Fin N → ℂ) : |(star y ⬝ᵥ (V *ᵥ y)).re| ≤ N * M * (star y ⬝ᵥ y).re := by sorry
