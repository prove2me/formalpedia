-- Prove2me | Theorems.hex_20.hex_48.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_dc_dc
-- name    : PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.dc_dc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:04.411081+00:00
-- url     : https://prove2.me/theorems/2048ae28-4443-5fa1-a0b6-d81ca2b51c0c
-- title:
--   Norm Trace Lemmas: dc dc
-- statement:
--   The Norm Trace Lemmas construction uses the dc dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SuccAboveEqFc.lean#L43-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SuccAboveEqFc.lean#L43-L84

import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_2b.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SuccAboveEqFc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
variable {Y : Type}

theorem PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.dc_dc {m : ℕ} (F : (Fin (m + 1) → Y) → ℝ) : dc (dc F) = 0 := by sorry
