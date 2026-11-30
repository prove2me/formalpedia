-- Prove2me | Theorems.hex_39.hex_c0.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_succAbove_eq_fc
-- name    : PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.succAbove_eq_fc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:59:24.498546+00:00
-- url     : https://prove2.me/theorems/39c07e44-3d9a-5dd3-ad46-599d2d9be9e3
-- title:
--   Norm Trace Lemmas: succ Above eq fc
-- statement:
--   The Norm Trace Lemmas construction uses the succ Above eq fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SuccAboveEqFc.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SuccAboveEqFc.lean#L18-L25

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

theorem PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.succAbove_eq_fc {n : ℕ} (i : Fin (n + 1)) (l : Fin n) : i.succAbove l = fc i l := by sorry
