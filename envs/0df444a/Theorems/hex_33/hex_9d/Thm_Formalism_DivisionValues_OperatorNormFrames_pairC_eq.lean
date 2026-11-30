-- Prove2me | Theorems.hex_33.hex_9d.Thm_Formalism_DivisionValues_OperatorNormFrames_pairC_eq
-- name    : Formalism.DivisionValues.OperatorNormFrames.pairC_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:59:49.293616+00:00
-- url     : https://prove2.me/theorems/339d00eb-3e6f-4ca9-a81c-7f9128ec2124
-- title:
--   Operator Norm Frames: pair C eq
-- statement:
--   The Operator Norm Frames construction uses the pair C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/DescendedNorm.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/DescendedNorm.lean#L86-L94

import Mathlib
import Definitions.hex_a5.hex_f9.Def_Formalism_QuotientMetricDivisors_HeightBoundExactNorms
import Definitions.hex_e2.hex_bc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionThirdStepMean
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_dd.hex_66.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DescendedNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.DivisionValues
open Formalism.DivisionValues.OperatorNormFrames

theorem Formalism.DivisionValues.OperatorNormFrames.pairC_eq {K : Type} [Field K] [NumberField K] {a D : ℕ} (v : InfinitePlace K)
    (B : (Fin a → K) →ₗ[K] Module.Dual K (Fin D → K)) (x : Fin a → ℂ) (y : Fin D → ℂ) :
    pairC v B x y = y ⬝ᵥ (pmat v B).mulVec x := by sorry
