-- Prove2me | Theorems.hex_35.hex_f6.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_re_nonneg_psd
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.re_nonneg_psd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:20:52.989456+00:00
-- url     : https://prove2.me/theorems/35f64fd0-b843-4a81-bbc2-578a2ac5c61f
-- title:
--   Basic Aux: re nonneg psd
-- statement:
--   The Basic Aux construction uses the re nonneg psd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L34-L37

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.re_nonneg_psd {H : Matrix n n ℂ} (hH : H.PosSemidef) (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ (H *ᵥ x)).re := by sorry
