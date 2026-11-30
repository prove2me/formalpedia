-- Prove2me | Theorems.hex_23.hex_47.Thm_PositivityTheory_KB_HeightDistance_ht_lower
-- name    : PositivityTheory.KB.HeightDistance.ht_lower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:12:15.054343+00:00
-- url     : https://prove2.me/theorems/2347ced3-08fb-5d11-b534-00042cc702c6
-- title:
--   Height Distance: ht lower
-- statement:
--   The Height Distance construction uses the ht lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/ContinuousHt.lean#L183-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/ContinuousHt.lean#L183-L189

import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.HeightDistance.ht_lower [IsTotallyComplex L] (hN : 1 ≤ N) :
    ∃ c, 0 < c ∧ ∀ x : Gp L N, c ≤ ht x := by sorry
