-- Prove2me | solution 1 for GlobalTheory.T.nnW_eq_pow_mul_and_c2_cHalf_le_of_weight_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:21.933129+00:00
-- url     : https://prove2.me/submissions/65f85162-3264-4633-ad00-2d3eb667f0f0

import Mathlib
import Definitions.hex_ce.hex_11.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_WeightNormalizerAndExponentsOfWeightSum
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_17.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_WeightNormalizerAndExponentsOfWeightSumStatement
import Theorems.hex_9c.hex_d8.Thm_GlobalTheory_PlaceScalar_weight_normalizer_and_exponents_of_weight_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (j : ℕ) (wL wF w : WeightFamilies.Wt D j) (k : ℕ), (∀ τ i, w.aP τ i = wF.aP τ i + k * wL.aP τ i) → (∀ τ i, w.aM τ i = wF.aM τ i + k * wL.aM τ i) → nnW B hinj EX w = nnW B hinj EX wL ^ k * nnW B hinj EX wF ∧ c2 D w ≤ k * c2 D wL + c2 D wF ∧ Formalism.MainNotions.DIV.Cons.cHalf w ≤ k * Formalism.MainNotions.DIV.Cons.cHalf wL + Formalism.MainNotions.DIV.Cons.cHalf wF := by
  first | exact @GlobalTheory.PlaceScalar.weight_normalizer_and_exponents_of_weight_sum | exact GlobalTheory.PlaceScalar.weight_normalizer_and_exponents_of_weight_sum | (intros; apply GlobalTheory.PlaceScalar.weight_normalizer_and_exponents_of_weight_sum <;> assumption)
end _root_.GlobalTheory.T
