-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4059_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:06.711074+00:00
-- url     : https://prove2.me/submissions/63512df8-de98-4e8f-94f7-363ec45870b3

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_71.hex_1e.Def_OAIQ842AE010
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_d2.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_q842
import Theorems.hex_30.hex_b3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_q842
import Theorems.hex_57.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_q842
import Theorems.hex_04.hex_04.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_q842
import Theorems.hex_0d.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_q842
import Theorems.hex_d3.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_q842
import Theorems.hex_5a.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Generate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

private theorem ec59007_1512_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec59007_1512_1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_1512_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_32 p).1

private theorem ec59007_1512_1_154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_91 p)

private theorem ec59007_1512_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_103 p)

private theorem ec59007_1512_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1512_1_91 p) ec59007_1512_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec59007_1512_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_114 ((by decide +kernel))).2

private theorem ec59007_1512_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_115 ((by decide +kernel))).2

private theorem ec59007_1512_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_419 p).2.1

private theorem ec59007_1512_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_502 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_502 p))) (ec59007_1512_1_502 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_502 p)

private theorem ec59007_1512_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_501 p)

private theorem ec59007_1512_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_503 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1512_1_503 p)

private theorem ec59007_1512_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_502 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_509 p).1

private theorem ec59007_1512_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).1

private theorem ec59007_1512_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (@LE.le Real Real.instLE (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1512_1_500 p)

private theorem ec59007_1512_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_527 p).1

private theorem ec59007_1512_1_585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_1512_1_468 ec59007_1512_1_75) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_1512_1_75) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_1512_1_75) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_1512_1_468 ec59007_1512_1_75 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_1512_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_501 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_501 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_1512_1_501 p)).2.1 (ec59007_1512_1_386 p)

private theorem ec59007_1512_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_502 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_502 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_1512_1_502 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1512_1_103 p) ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

private theorem ec59007_1512_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_678 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_678 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1512_1_678 p)

private theorem ec59007_1512_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LT.lt Real Real.instLT (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LE.le Real Real.instLE (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LE.le Real Real.instLE (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LE.le Real Real.instLE (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_545 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_545 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)

private theorem ec59007_1512_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_515 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_515 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_50 p) (ec59007_1512_1_526 p)

private theorem ec59007_1512_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_521 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_521 p) (ec59007_1512_1_91 p) (ec59007_1512_1_21 p) (ec59007_1512_1_524 p)

private theorem ec59007_1512_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_871 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_873 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_113 ec59007_1512_1_789 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_1565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_15 ec59007_1512_1_327 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873

private theorem ec59007_1512_1_2221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_678 p) (ec59007_1512_1_545 p) (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec59007_1512_1_587 p (ec59007_1512_1_678 p)) (ec59007_1512_1_934 p) (ec59007_1512_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_678 p) (ec59007_1512_1_649 p) (ec59007_1512_1_778 p) (ec59007_1512_1_1080 p) (ec59007_1512_1_514 p) (ec59007_1512_1_689 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec59007_1512_1_503 p) ec59007_1512_1_133 (ec59007_1512_1_778 p) (ec59007_1512_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec59007_1512_1_778 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1512_1_678 p) (ec59007_1512_1_503 p) (ec59007_1512_1_778 p) (ec59007_1512_1_649 p) (ec59007_1512_1_1080 p) (ec59007_1512_1_689 p) (ec59007_1512_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_778 p) ec59007_1512_1_133 (ec59007_1512_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec59007_1512_1_778 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_805 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1512_1_678 p) (ec59007_1512_1_545 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_1512_1_133 (ec59007_1512_1_545 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec59007_1512_1_2228 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (Nat.add ec59007_1512_1_338 ec59007_1512_1_474) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 (nat_lit 0) (ec59007_1512_1_118 ec59007_1512_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_1512_1_864) (ec59007_1512_1_871 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1512_1_864 ec59007_1512_1_338 ec59007_1512_1_474 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1512_1_864 ec59007_1512_1_235 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_864 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_1512_1_864) (ec59007_1512_1_863 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1512_1_1565) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1512_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_1512_1_133) ec59007_1512_1_665 ec59007_1512_1_251 ec59007_1512_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_864 ec59007_1512_1_133 ec59007_1512_1_158 (nat_lit 10000000000) (ec59007_1512_1_871 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1512_1_1565)) (ec59007_1512_1_863 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_1512_1_665 ec59007_1512_1_133 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_1512_1_585)))

private theorem ec59007_1512_1_2248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_103 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 (ec59007_1512_1_103 p) ec59007_1512_1_2228 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_1512_1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_934 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_805 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) (ec59007_1512_1_2221 p)

private theorem ec59007_1512_1_2255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) ec59007_1512_1_133 ec59007_1512_1_908 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1512_1_133) (Nat.mul n ec59007_1512_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2267 p c i ec59007_1512_1_133 ec59007_1512_1_908

private theorem ec59007_1512_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_774 p).1 ((ec59007_1512_1_420 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_521 p) (ec59007_1512_1_91 p) (ec59007_1512_1_524 p) (ec59007_1512_1_21 p))) ((ec59007_1512_1_527 p).2.1 ((ec59007_1512_1_419 p).1 (ec59007_1512_1_2248 p)))

private theorem ec59007_1512_1_2284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_545 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_774 p).2.2.2.2.2.2.2.2.2.2.1 (ec59007_1512_1_2280 p)

private theorem ec59007_1512_1_2378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_866 (ec59007_1512_1_2224 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_866 (ec59007_1512_1_163 p) (ec59007_1512_1_2224 p c i) (ec59007_1512_1_2256 p c i)

private theorem ec59007_1512_1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_841 (ec59007_1512_1_2216 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_841 (ec59007_1512_1_531 p) (ec59007_1512_1_2216 p c i) (ec59007_1512_1_2378 p c i)

private theorem ec59007_1512_1_2394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1512_1_531 p))) (Nat.mul (nat_lit 65536) ec59007_1512_1_1391) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2262 p c i (ec59007_1512_1_531 p) ec59007_1512_1_1391 (nat_lit 65536) (ec59007_1512_1_2259 p c i ec59007_1512_1_841 (ec59007_1512_1_531 p) (ec59007_1512_1_2216 p c i) (ec59007_1512_1_2378 p c i))

private theorem ec59007_1512_1_2414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_807) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_807 (ec59007_1512_1_155 p) (ec59007_1512_1_2194 p c i) (ec59007_1512_1_2389 p c i)

private theorem ec59007_1512_1_2415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_807 (ec59007_1512_1_2194 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_807 (ec59007_1512_1_155 p) (ec59007_1512_1_2194 p c i) (ec59007_1512_1_2389 p c i)

private theorem ec59007_1512_1_2421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_607 p) ec59007_1512_1_1519 → @LT.lt Real Real.instLT (ec59007_1512_1_562 p) (ec59007_1512_1_607 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1394 ec59007_1512_1_1519) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2266 p c i (ec59007_1512_1_562 p) (ec59007_1512_1_607 p) ec59007_1512_1_1394 ec59007_1512_1_1519 (ec59007_1512_1_2394 p c i)

private theorem ec59007_1512_1_2433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_155 p)) (Nat.mul (nat_lit 3) ec59007_1512_1_1373) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2267 p c i (ec59007_1512_1_155 p) ec59007_1512_1_1373 (nat_lit 3) (ec59007_1512_1_2414 p c i)

private theorem ec59007_1512_1_2452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_795 (ec59007_1512_1_2184 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_795 (ec59007_1512_1_529 p) (ec59007_1512_1_2184 p c i) (ec59007_1512_1_2415 p c i)

private theorem ec59007_1512_1_2453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_529 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_795) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_795 (ec59007_1512_1_529 p) (ec59007_1512_1_2184 p c i) (ec59007_1512_1_2415 p c i)

private theorem ec59007_1512_1_2473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1512_1_529 p))) (Nat.mul (nat_lit 65536) ec59007_1512_1_1362) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2262 p c i (ec59007_1512_1_529 p) ec59007_1512_1_1362 (nat_lit 65536) (ec59007_1512_1_2453 p c i)

private theorem ec59007_1512_1_2491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_782 (ec59007_1512_1_2177 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_782 (ec59007_1512_1_83 p) (ec59007_1512_1_2177 p c i) (ec59007_1512_1_2452 p c i)

private theorem ec59007_1512_1_2502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_608 p) ec59007_1512_1_1494 → @LT.lt Real Real.instLT (ec59007_1512_1_557 p) (ec59007_1512_1_608 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1374 ec59007_1512_1_1494) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2266 p c i (ec59007_1512_1_557 p) (ec59007_1512_1_608 p) ec59007_1512_1_1374 ec59007_1512_1_1494 (ec59007_1512_1_2473 p c i)

private theorem ec59007_1512_1_2526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_768 (ec59007_1512_1_2170 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_768 (ec59007_1512_1_497 p) (ec59007_1512_1_2170 p c i) (ec59007_1512_1_2491 p c i)

private theorem ec59007_1512_1_2564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_759 (ec59007_1512_1_2160 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_759 (ec59007_1512_1_490 p) (ec59007_1512_1_2160 p c i) (ec59007_1512_1_2526 p c i)

private theorem ec59007_1512_1_2593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_747 (ec59007_1512_1_2148 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_747 (ec59007_1512_1_161 p) (ec59007_1512_1_2148 p c i) (ec59007_1512_1_2564 p c i)

private theorem ec59007_1512_1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_730 (ec59007_1512_1_2139 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_730 (ec59007_1512_1_627 p) (ec59007_1512_1_2139 p c i) (ec59007_1512_1_2593 p c i)

private theorem ec59007_1512_1_2650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_710 (ec59007_1512_1_2129 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_710 (ec59007_1512_1_484 p) (ec59007_1512_1_2129 p c i) (ec59007_1512_1_2619 p c i)

private theorem ec59007_1512_1_2671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_685 (ec59007_1512_1_2119 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_685 (ec59007_1512_1_176 p) (ec59007_1512_1_2119 p c i) (ec59007_1512_1_2650 p c i)

private theorem ec59007_1512_1_2695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_668) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_668 (ec59007_1512_1_946 p) (ec59007_1512_1_2096 p c i) (ec59007_1512_1_2671 p c i)

private theorem ec59007_1512_1_2697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_668 (ec59007_1512_1_2096 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_668 (ec59007_1512_1_946 p) (ec59007_1512_1_2096 p c i) (ec59007_1512_1_2671 p c i)

private theorem ec59007_1512_1_2730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_643 (ec59007_1512_1_2076 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_643 (ec59007_1512_1_1076 p) (ec59007_1512_1_2076 p c i) (ec59007_1512_1_2697 p c i)

private theorem ec59007_1512_1_2758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_625 (ec59007_1512_1_2068 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_625 (ec59007_1512_1_51 p) (ec59007_1512_1_2068 p c i) (ec59007_1512_1_2730 p c i)

private theorem ec59007_1512_1_2773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_603 (ec59007_1512_1_2057 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_603 (ec59007_1512_1_493 p) (ec59007_1512_1_2057 p c i) (ec59007_1512_1_2758 p c i)

private theorem ec59007_1512_1_2800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_589 (ec59007_1512_1_2045 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_589 (ec59007_1512_1_59 p) (ec59007_1512_1_2045 p c i) (ec59007_1512_1_2773 p c i)

private theorem ec59007_1512_1_2801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_589 (ec59007_1512_1_59 p) (ec59007_1512_1_2045 p c i) (ec59007_1512_1_2773 p c i)

private theorem ec59007_1512_1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_572 (ec59007_1512_1_2014 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_572 (ec59007_1512_1_495 p) (ec59007_1512_1_2014 p c i) (ec59007_1512_1_2800 p c i)

private theorem ec59007_1512_1_2853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_501 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_554) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_554 (ec59007_1512_1_501 p) (ec59007_1512_1_1994 p c i) (ec59007_1512_1_2829 p c i)

private theorem ec59007_1512_1_2854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_554 (ec59007_1512_1_1994 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_554 (ec59007_1512_1_501 p) (ec59007_1512_1_1994 p c i) (ec59007_1512_1_2829 p c i)

private theorem ec59007_1512_1_2874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) ec59007_1512_1_190 ec59007_1512_1_919 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_501 p) ec59007_1512_1_190) (Nat.add ec59007_1512_1_1138 ec59007_1512_1_919) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2260 p c i (ec59007_1512_1_501 p) ec59007_1512_1_190 ec59007_1512_1_1138 ec59007_1512_1_919 (ec59007_1512_1_2853 p c i)

private theorem ec59007_1512_1_2877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_520 (ec59007_1512_1_1964 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_520 (ec59007_1512_1_543 p) (ec59007_1512_1_1964 p c i) (ec59007_1512_1_2854 p c i)

private theorem ec59007_1512_1_2879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_543 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_520) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_520 (ec59007_1512_1_543 p) (ec59007_1512_1_1964 p c i) (ec59007_1512_1_2854 p c i)

private theorem ec59007_1512_1_2912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_59 p) ec59007_1512_1_1165 → @LE.le Real Real.instLE (ec59007_1512_1_543 p) (ec59007_1512_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1115 ec59007_1512_1_1165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2268 p c i (ec59007_1512_1_543 p) (ec59007_1512_1_59 p) ec59007_1512_1_1115 ec59007_1512_1_1165 (ec59007_1512_1_2879 p c i)

private theorem ec59007_1512_1_2916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_483 (ec59007_1512_1_1943 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_483 (ec59007_1512_1_99 p i) (ec59007_1512_1_1943 p c) (ec59007_1512_1_2877 p c i)

private theorem ec59007_1512_1_2946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_471 (ec59007_1512_1_1916 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_471 (ec59007_1512_1_502 p) (ec59007_1512_1_1916 p c) (ec59007_1512_1_2916 p c i)

private theorem ec59007_1512_1_2947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_502 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_471 (ec59007_1512_1_502 p) (ec59007_1512_1_1916 p c) (ec59007_1512_1_2916 p c i)

private theorem ec59007_1512_1_2971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) ec59007_1512_1_190 ec59007_1512_1_919 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_502 p) ec59007_1512_1_190) (Nat.add ec59007_1512_1_1086 ec59007_1512_1_919) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2260 p c i (ec59007_1512_1_502 p) ec59007_1512_1_190 ec59007_1512_1_1086 ec59007_1512_1_919 (ec59007_1512_1_2947 p c i)

private theorem ec59007_1512_1_2974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_547 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_448) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_448 (ec59007_1512_1_547 p) (ec59007_1512_1_1860 p c) (ec59007_1512_1_2946 p c i)

private theorem ec59007_1512_1_2977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_448 (ec59007_1512_1_1860 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_448 (ec59007_1512_1_547 p) (ec59007_1512_1_1860 p c) (ec59007_1512_1_2946 p c i)

private theorem ec59007_1512_1_3000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_163 p) ec59007_1512_1_1392 → @LE.le Real Real.instLE (ec59007_1512_1_547 p) (ec59007_1512_1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1065 ec59007_1512_1_1392) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2268 p c i (ec59007_1512_1_547 p) (ec59007_1512_1_163 p) ec59007_1512_1_1065 ec59007_1512_1_1392 (ec59007_1512_1_2974 p c i)

private theorem ec59007_1512_1_3003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_414 (ec59007_1512_1_1830 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_414 (ec59007_1512_1_196 c) (ec59007_1512_1_1830 p c) (ec59007_1512_1_2977 p c i)

private theorem ec59007_1512_1_3031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_347 (ec59007_1512_1_1707 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_347 (ec59007_1512_1_452 p c) (ec59007_1512_1_1707 p) (ec59007_1512_1_3003 p c i)

private theorem ec59007_1512_1_3067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_822 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_325 (ec59007_1512_1_822 p) (ec59007_1512_1_1481 p) (ec59007_1512_1_3031 p c i)

private theorem ec59007_1512_1_3068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_822 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_325 (ec59007_1512_1_822 p) (ec59007_1512_1_1481 p) (ec59007_1512_1_3031 p c i)

private theorem ec59007_1512_1_3069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_325 (ec59007_1512_1_1481 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_325 (ec59007_1512_1_822 p) (ec59007_1512_1_1481 p) (ec59007_1512_1_3031 p c i)

private theorem ec59007_1512_1_3083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_547 p) (ec59007_1512_1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1065 ec59007_1512_1_1392) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3000 p c i (ec59007_1512_1_2255 p c i ec59007_1512_1_866 (ec59007_1512_1_163 p) (ec59007_1512_1_2224 p c i) (ec59007_1512_1_2256 p c i))

private theorem ec59007_1512_1_3084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1065 ec59007_1512_1_1392) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3083 p c i (ec59007_1512_1_831 p)

private theorem ec59007_1512_1_3090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_533 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_247) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_247 (ec59007_1512_1_533 p) (ec59007_1512_1_1269 p) (ec59007_1512_1_3069 p c i)

private theorem ec59007_1512_1_3091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_247 (ec59007_1512_1_1269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_247 (ec59007_1512_1_533 p) (ec59007_1512_1_1269 p) (ec59007_1512_1_3069 p c i)

private theorem ec59007_1512_1_3092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_247) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_247 (ec59007_1512_1_533 p) (ec59007_1512_1_1269 p) (ec59007_1512_1_3069 p c i)

private theorem ec59007_1512_1_3096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_946 p) ec59007_1512_1_1225 → @Eq Real (ec59007_1512_1_946 p) (ec59007_1512_1_822 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1007 ec59007_1512_1_1225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_822 p) (ec59007_1512_1_946 p) ec59007_1512_1_1007 ec59007_1512_1_1225 (ec59007_1512_1_3068 p c i)

private theorem ec59007_1512_1_3108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 15848429322279321599)) ec59007_1512_1_1682) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1682 Bool.false (nat_lit 15848429322279321599) (ec59007_1512_1_3084 p c i)

private theorem ec59007_1512_1_3118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p))) ec59007_1512_1_973 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1512_1_2258 p c i) (ec59007_1512_1_533 p) ec59007_1512_1_973 (ec59007_1512_1_3090 p c i)

private theorem ec59007_1512_1_3119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_157 (ec59007_1512_1_574 p) (ec59007_1512_1_951 p) (ec59007_1512_1_3091 p c i)

private theorem ec59007_1512_1_3120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_157 (ec59007_1512_1_951 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_157 (ec59007_1512_1_574 p) (ec59007_1512_1_951 p) (ec59007_1512_1_3091 p c i)

private theorem ec59007_1512_1_3121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_574 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_157 (ec59007_1512_1_574 p) (ec59007_1512_1_951 p) (ec59007_1512_1_3091 p c i)

private theorem ec59007_1512_1_3123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_223 p) ec59007_1512_1_1382 → @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_995 ec59007_1512_1_1382) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2263 p c i (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) ec59007_1512_1_995 ec59007_1512_1_1382 (ec59007_1512_1_3092 p c i)

private theorem ec59007_1512_1_3139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_107 (ec59007_1512_1_690 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_107 ec59007_1512_1_488 (ec59007_1512_1_690 p) (ec59007_1512_1_3120 p c i)

private theorem ec59007_1512_1_3142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_574 p) ec59007_1512_1_968 → @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_973 ec59007_1512_1_968) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_540 p) (ec59007_1512_1_574 p) ec59007_1512_1_973 ec59007_1512_1_968 (ec59007_1512_1_3118 p c i)

private theorem ec59007_1512_1_3164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_532 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_10 (ec59007_1512_1_532 p) ec59007_1512_1_311 (ec59007_1512_1_3139 p c i)

private theorem ec59007_1512_1_3165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_10 ec59007_1512_1_311 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_10 (ec59007_1512_1_532 p) ec59007_1512_1_311 (ec59007_1512_1_3139 p c i)

private theorem ec59007_1512_1_3187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) ec59007_1512_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1169407678713443044964184332221820436480)) (ec59007_1512_1_3165 p c i)

private theorem ec59007_1512_1_3189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_574 p)) ec59007_1512_1_961 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_532 p) (ec59007_1512_1_574 p))) (Nat.add ec59007_1512_1_932 ec59007_1512_1_961) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2269 p c i (ec59007_1512_1_532 p) (ec59007_1512_1_574 p) ec59007_1512_1_932 ec59007_1512_1_961 (ec59007_1512_1_3164 p c i)

private theorem ec59007_1512_1_3203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_1512_1_133) (Nat.mul (nat_lit 1048576) ec59007_1512_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2274 p c i (nat_lit 1048576) (ec59007_1512_1_3187 p c i)

private theorem ec59007_1512_1_3280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_995 ec59007_1512_1_1382) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3123 p c i (ec59007_1512_1_2433 p c i)

private theorem ec59007_1512_1_3281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_995 ec59007_1512_1_1382) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3280 p c i (ec59007_1512_1_427 p)

private theorem ec59007_1512_1_3302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1641) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1641 Bool.false (nat_lit 6553599) (ec59007_1512_1_3281 p c i)

private theorem ec59007_1512_1_3509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_543 p) (ec59007_1512_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1115 ec59007_1512_1_1165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2912 p c i (ec59007_1512_1_2801 p c i)

private theorem ec59007_1512_1_3510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1115 ec59007_1512_1_1165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3509 p c i (ec59007_1512_1_800 p)

private theorem ec59007_1512_1_3520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 24182783999)) ec59007_1512_1_1589) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1589 Bool.false (nat_lit 24182783999) (ec59007_1512_1_3510 p c i)

private theorem ec59007_1512_1_3525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_946 p) (ec59007_1512_1_822 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1007 ec59007_1512_1_1225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3096 p c i (ec59007_1512_1_2695 p c i)

private theorem ec59007_1512_1_3544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1858 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1599 ec59007_1512_1_1858) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1599 ec59007_1512_1_1858 Bool.false Bool.true (ec59007_1512_1_3520 p c i)

private theorem ec59007_1512_1_3546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1007 ec59007_1512_1_1225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3525 p c i (ec59007_1512_1_2250 p)

private theorem ec59007_1512_1_3567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1576) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1576 Bool.false (nat_lit 6553599) (ec59007_1512_1_3546 p c i)

private theorem ec59007_1512_1_3586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1691 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1584 ec59007_1512_1_1691) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1584 ec59007_1512_1_1691 Bool.false Bool.false (ec59007_1512_1_3567 p c i)

private theorem ec59007_1512_1_3687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_501 p) ec59007_1512_1_190) (Nat.add ec59007_1512_1_1138 ec59007_1512_1_919) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2874 p c i (ec59007_1512_1_3203 p c i)

private theorem ec59007_1512_1_3714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_502 p) ec59007_1512_1_190) (Nat.add ec59007_1512_1_1086 ec59007_1512_1_919) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2971 p c i (ec59007_1512_1_3203 p c i)

private theorem ec59007_1512_1_3734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_973 ec59007_1512_1_968) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3142 p c i (ec59007_1512_1_3119 p c i)

private theorem ec59007_1512_1_3735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_973 ec59007_1512_1_968) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3734 p c i (ec59007_1512_1_534 p)

private theorem ec59007_1512_1_3737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_562 p) (ec59007_1512_1_607 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1394 ec59007_1512_1_1519) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2421 p c i (ec59007_1512_1_3687 p c i)

private theorem ec59007_1512_1_3738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1394 ec59007_1512_1_1519) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3737 p c i (ec59007_1512_1_680 p)

private theorem ec59007_1512_1_3739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1486) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1486 Bool.false (nat_lit 6553599) (ec59007_1512_1_3735 p c i)

private theorem ec59007_1512_1_3742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 24182783999)) ec59007_1512_1_1876) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1876 Bool.true (nat_lit 24182783999) (ec59007_1512_1_3738 p c i)

private theorem ec59007_1512_1_3743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_532 p) (ec59007_1512_1_574 p))) (Nat.add ec59007_1512_1_932 ec59007_1512_1_961) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3189 p c i (ec59007_1512_1_3121 p c i)

private theorem ec59007_1512_1_3744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1652 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1488 ec59007_1512_1_1652) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1488 ec59007_1512_1_1652 Bool.false Bool.false (ec59007_1512_1_3739 p c i)

private theorem ec59007_1512_1_3747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_822 p) ec59007_1512_1_1003 → @Eq Real (ec59007_1512_1_822 p) (ec59007_1512_1_787 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1465 ec59007_1512_1_1003) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_787 p) (ec59007_1512_1_822 p) ec59007_1512_1_1465 ec59007_1512_1_1003 (ec59007_1512_1_3743 p c i)

private theorem ec59007_1512_1_3749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1734 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1878 ec59007_1512_1_1734) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1878 ec59007_1512_1_1734 Bool.true Bool.false (ec59007_1512_1_3742 p c i)

private theorem ec59007_1512_1_3774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_557 p) (ec59007_1512_1_608 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1374 ec59007_1512_1_1494) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2502 p c i (ec59007_1512_1_3714 p c i)

private theorem ec59007_1512_1_3775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1374 ec59007_1512_1_1494) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3774 p c i (ec59007_1512_1_681 p)

private theorem ec59007_1512_1_3815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1584 ec59007_1512_1_1691) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3586 p c i (ec59007_1512_1_3108 p c i)

private theorem ec59007_1512_1_3895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_822 p) (ec59007_1512_1_787 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1465 ec59007_1512_1_1003) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3747 p c i (ec59007_1512_1_3067 p c i)

private theorem ec59007_1512_1_3900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1465 ec59007_1512_1_1003) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3895 p c i (ec59007_1512_1_2284 p)

private theorem ec59007_1512_1_3902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1715) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1715 Bool.false (nat_lit 6553599) (ec59007_1512_1_3900 p c i)

private theorem ec59007_1512_1_3917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1488 ec59007_1512_1_1652) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3744 p c i (ec59007_1512_1_3302 p c i)

private theorem ec59007_1512_1_3918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1962 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1936 ec59007_1512_1_1962) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1936 ec59007_1512_1_1962 Bool.false Bool.false (ec59007_1512_1_3917 p c i)

private theorem ec59007_1512_1_3937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1599 ec59007_1512_1_1858) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3544 p c i (ec59007_1512_1_3775 p c i)

private theorem ec59007_1512_1_3940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_2023 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2001 ec59007_1512_1_2023) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_2001 ec59007_1512_1_2023 Bool.true Bool.true (ec59007_1512_1_3937 p c i)

private theorem ec59007_1512_1_3997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1878 ec59007_1512_1_1734) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3749 p c i (ec59007_1512_1_3902 p c i)

private theorem ec59007_1512_1_4008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1936 ec59007_1512_1_1962) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3918 p c i (ec59007_1512_1_3815 p c i)

private theorem ec59007_1512_1_4009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_2132 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2089 ec59007_1512_1_2132) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_2089 ec59007_1512_1_2132 Bool.false Bool.true (ec59007_1512_1_4008 p c i)

private theorem ec59007_1512_1_4042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2001 ec59007_1512_1_2023) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3940 p c i (ec59007_1512_1_3997 p c i)

private theorem ec59007_1512_1_4057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2089 ec59007_1512_1_2132) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4009 p c i (ec59007_1512_1_4042 p c i)

private theorem ec59007_1512_1_4059_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_2286 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2252 ec59007_1512_1_2286) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_2252 ec59007_1512_1_2286 Bool.true Bool.true (ec59007_1512_1_4057 p c i)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4059_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4059_q842_oai
