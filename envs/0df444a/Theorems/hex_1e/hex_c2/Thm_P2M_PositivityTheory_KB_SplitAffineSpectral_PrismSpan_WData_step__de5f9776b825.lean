-- Prove2me | Theorems.hex_1e.hex_c2.Thm_P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_step__de5f9776b825
-- name    : P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_step__de5f9776b825
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:15.764978+00:00
-- url     : https://prove2.me/theorems/1ec2f403-2de9-55db-b184-d49f1c770efc
-- title:
--   P2 M Positivity Theory KB Split Affine Spectral Prism Span WData step  de5f9776b825: P2 M Positivity Theory KB Split Affine Spectral Prism Span WData step  de5f9776b825
-- statement:
--   The P2 M Positivity Theory KB Split Affine Spectral Prism Span WData step  de5f9776b825 construction uses the P2 M Positivity Theory KB Split Affine Spectral Prism Span WData step  de5f9776b825 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanStep.lean#L142-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanStep.lean#L142-L230

import Definitions.hex_e2.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanInj
import Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {G P : Type} [Group G] [Group P]
variable (W : WData G P)

theorem P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_step__de5f9776b825 (W' : WData G P) (hG : SpanFor G) : SpanFor P := by sorry

alias «PositivityTheory».«KB».«SplitAffineSpectral».«PrismSpan».«WData».«step'» := P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_step__de5f9776b825
