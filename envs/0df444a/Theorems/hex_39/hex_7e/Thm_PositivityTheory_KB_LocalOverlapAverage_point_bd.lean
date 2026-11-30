-- Prove2me | Theorems.hex_39.hex_7e.Thm_PositivityTheory_KB_LocalOverlapAverage_point_bd
-- name    : PositivityTheory.KB.LocalOverlapAverage.point_bd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:22.132537+00:00
-- url     : https://prove2.me/theorems/397e928e-68e4-457a-945e-e8260e50de57
-- title:
--   Local Overlap Average: point bd
-- statement:
--   The Local Overlap Average construction uses the point bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/Unfold.lean#L135-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/Unfold.lean#L135-L150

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

theorem PositivityTheory.KB.LocalOverlapAverage.point_bd {q : ℕ} {ω : Form (HS L N) q} (hω : ∀ s, FInv ω (scal L N s))
    (c : InfinitePlace L → ℂˣ) (t s : Sp L N) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ w i j, ‖(((ofS L N s * (scal L N c * ofS L N t)) w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ B) :
    ‖ω (actL (ofS L N s) (actL (scal L N c * ofS L N t) (one L N).1))‖ ≤
      ‖fr ω (ofS L N (s * t))‖ * (N * (N * B * B)) ^ q := by sorry
