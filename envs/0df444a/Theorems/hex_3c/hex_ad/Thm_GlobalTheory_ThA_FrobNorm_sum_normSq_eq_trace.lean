-- Prove2me | Theorems.hex_3c.hex_ad.Thm_GlobalTheory_ThA_FrobNorm_sum_normSq_eq_trace
-- name    : GlobalTheory.ThA.FrobNorm.sum_normSq_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:57:23.877103+00:00
-- url     : https://prove2.me/theorems/3cade77b-a61e-553d-9574-17f67c1a00f4
-- title:
--   Frob Norm: sum norm Sq eq trace
-- statement:
--   The Frob Norm construction uses the sum norm Sq eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqEqTrace.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqEqTrace.lean#L12-L18

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.FrobNorm
variable {k r : ℕ}

theorem GlobalTheory.ThA.FrobNorm.sum_normSq_eq_trace (g : B.Mat k r) :
    (∑ i, ∑ j, Complex.normSq (g i j)) = (trace (gᴴ * g)).re := by sorry
