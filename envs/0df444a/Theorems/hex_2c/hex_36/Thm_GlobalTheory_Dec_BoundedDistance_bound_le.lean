-- Prove2me | Theorems.hex_2c.hex_36.Thm_GlobalTheory_Dec_BoundedDistance_bound_le
-- name    : GlobalTheory.Dec.BoundedDistance.bound_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:42:48.811134+00:00
-- url     : https://prove2.me/theorems/2c36779f-b48f-5012-8738-d963f70ce2fb
-- title:
--   Bounded Distance: bound le
-- statement:
--   The Bounded Distance construction uses the bound le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountRationalElementsBoundedDistance.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountRationalElementsBoundedDistance.lean#L11-L32

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizePos
import Definitions.hex_b4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountRationalElementsBoundedDistance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.BoundedDistance

theorem GlobalTheory.Dec.BoundedDistance.bound_le (s la R : ℝ) (m f : ℕ) (hs : 1 ≤ s) (hla : 0 < la) (hla1 : la ≤ 1) (hR : 0 ≤ R) (hf : 0 < f) :
    (1 + 2 * s * Real.exp (R / f) / la) ^ (2 * (m * f)) ≤ (3 * s / la) ^ (2 * m * f) * Real.exp (2 * (m : ℝ) * R) := by sorry
