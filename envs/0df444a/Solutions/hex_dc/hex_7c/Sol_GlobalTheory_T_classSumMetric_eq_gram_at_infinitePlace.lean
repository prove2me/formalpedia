-- Prove2me | solution 1 for GlobalTheory.T.classSumMetric_eq_gram_at_infinitePlace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:16:19.387899+00:00
-- url     : https://prove2.me/submissions/3d9d322e-1272-47fb-ba62-3366af52aa71

import Mathlib
import Definitions.hex_fc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlace
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_f9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlaceStatement
import Theorems.hex_c7.hex_e8.Thm_GlobalTheory_ClassSumCoord_ipAt_eq_gram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] (T : Formalism.L2.Col.GSD K) (h : T.Ok), T.Rat → ∀ (v : InfinitePlace K) (φ : T.EqFun), T.ipAt h v φ.1 φ.1 = star (fun i => v.embedding ((T.toCSD h).basis.equivFun (T.res h φ) i)) ⬝ᵥ ((T.toCSD h).H.map v.embedding *ᵥ fun i => v.embedding ((T.toCSD h).basis.equivFun (T.res h φ) i)) := by
  first | exact @GlobalTheory.ClassSumCoord.ipAt_eq_gram | exact GlobalTheory.ClassSumCoord.ipAt_eq_gram | (intros; apply GlobalTheory.ClassSumCoord.ipAt_eq_gram <;> assumption)
