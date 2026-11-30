-- Prove2me | Theorems.hex_29.hex_b5.Thm_PositivityTheory_KB_LocalOverlapAverage_contOn_inv
-- name    : PositivityTheory.KB.LocalOverlapAverage.contOn_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:20:37.405795+00:00
-- url     : https://prove2.me/theorems/29b5114b-7bc1-5274-96eb-622a3c69c2d4
-- title:
--   Local Overlap Average: cont On inv
-- statement:
--   The Local Overlap Average construction uses the cont On inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/Unfold.lean#L160-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/Unfold.lean#L160-L171

import Definitions.hex_59.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_OverlapG
import Definitions.hex_95.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_UnfoldM
import Definitions.hex_78.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_Unfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped ENNReal NNReal ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.LocalOverlapAverage.contOn_inv : ContinuousOn (fun q : HS L N => fun w i j => (mat q w)⁻¹ i j) (Pos L N) := by sorry
