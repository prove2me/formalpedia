-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.format_sector
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:40:18.532274+00:00
-- url     : https://prove2.me/submissions/907fa979-5858-4171-908a-e421c40e2b72

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_08.hex_9f.Def_OAIQ840LP004
import Definitions.hex_2e.hex_cc.Def_OAIQ840LP006
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_87.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_be.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_79.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_max_rules
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_c9.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_f4.hex_48.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revEq
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale
import Theorems.hex_26.hex_af.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem int (n : Nat) : Scale ((n : ℤ):ℝ) 1 false n 1 := by simp [Scale, sgn]

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

end Scale

section Integer
variable (m n : ℤ)

theorem int_toNat : (m.toNat : ℝ) = max (m : ℝ) 0 := by exact_mod_cast (show (m.toNat : ℤ) = max m 0 by omega)

theorem int_add : ((m + n : ℤ):ℝ) = m +ₗ n := Int.cast_add ..
theorem int_neg : ((-m : ℤ):ℝ) = -ₗ m := Int.cast_neg ..
theorem int_sub : ((m - n : ℤ):ℝ) = m +ₗ (-ₗ n) := by
  simp [RealTerm.add, RealTerm.neg, sub_eq_add_neg]
theorem int_ceil (x : ℝ) :
    x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x +ₗ 1 :=
  ⟨Int.le_ceil x, Int.ceil_lt_add_one x⟩
end Integer

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

private theorem ec99905_2041_1_358 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_2545_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_2545_1_9 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_8 e ec_h0).1

private theorem ec99905_2545_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_8 e ec_h0).2

private theorem ec99905_2545_1_15 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_10 e ec_h0).2.2

private theorem ec99905_2545_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_29 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2545_1_29 e)

private theorem ec99905_2545_1_62 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_2545_1_19 (ec99905_2545_1_17 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec99905_2545_1_19) (@Nat.cast Real Real.instNatCast (ec99905_2545_1_17 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_2545_1_19 (ec99905_2545_1_17 e)

private theorem ec99905_2545_1_73 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_25 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2545_1_25 e) ec99905_2545_1_23)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2545_1_25 e) ec99905_2545_1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2545_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_25 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_25 e) → @LE.le Real Real.instLE (ec99905_2545_1_25 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2545_1_25 e) ec99905_2545_1_23) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_2545_1_25 e) ec99905_2545_1_23 ((by decide +kernel))).2

private theorem ec99905_2545_1_81 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2545_1_80)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_2545_1_80)) ec99905_2545_1_80) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_2545_1_80

private theorem ec99905_2545_1_84 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2545_1_80) :=
  ec99905_2545_1_81.1

private theorem ec99905_2545_1_88 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_82 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_82 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2545_1_82 e)

private theorem ec99905_2545_1_91 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec99905_2545_1_74 e) (ec99905_2545_1_5 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2545_1_74 e)) (@Nat.cast Real Real.instNatCast (ec99905_2545_1_5 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_2545_1_74 e) (ec99905_2545_1_5 e)

private theorem ec99905_2545_1_101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_2545_1_38 (ec99905_2545_1_46 e)) (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_2545_1_38 (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2545_1_19)

private theorem ec99905_2545_1_105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2545_1_103 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2545_1_103 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_2545_1_103 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_2545_1_103 e)

private theorem ec99905_2545_1_109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_94 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_94 e) → @LT.lt Real Real.instLT (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2545_1_94 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2545_1_94 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_94 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_94 e) → @LE.le Real Real.instLE (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2545_1_94 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2545_1_94 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_94 e) → @LE.le Real Real.instLE (ec99905_2545_1_94 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LE.le Real Real.instLE (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_94 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_29 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_94 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_29 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)

private theorem ec99905_2545_1_111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LT.lt Real Real.instLT (ec99905_2545_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_93 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2545_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_93 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LE.le Real Real.instLE (ec99905_2545_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_93 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2545_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_29 e) → @LE.le Real Real.instLE (ec99905_2545_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2545_1_93 e) → @LE.le Real Real.instLE (ec99905_2545_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_29 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_93 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_29 e) (ec99905_2545_1_93 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_29 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_93 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_2545_1_29 e) (ec99905_2545_1_93 e)

private theorem ec99905_2545_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_2545_1_107 e) ec99905_2545_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_107 e) ec99905_2545_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_2545_1_107 e) ec99905_2545_1_26

private theorem ec99905_2545_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_21 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e)

private theorem ec99905_2545_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e) ec99905_2545_1_21 (ec99905_2545_1_134 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e)

private theorem ec99905_2545_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_21 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e)

private theorem ec99905_2545_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_29 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec99905_2545_1_96 e)) (ec99905_2545_1_29 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_2545_1_96 e)).1 (ec99905_2545_1_10 e ec_h0).1

private theorem ec99905_2545_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_46 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2545_1_42 (ec99905_2545_1_46 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2545_1_42 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_2545_1_42 ec99905_2545_1_26 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2545_1_20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_2545_1_20 (ec99905_2545_1_17 e) (ec99905_2545_1_15 e ec_h0).1).1

private theorem ec99905_2545_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_36 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e)

private theorem ec99905_2545_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_32 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e)

private theorem ec99905_2545_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_32 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e)

private theorem ec99905_2545_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e)

private theorem ec99905_2545_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e) ec99905_2545_1_32 (ec99905_2545_1_196 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e)

private theorem ec99905_2545_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e) ec99905_2545_1_36 (ec99905_2545_1_197 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e)

private theorem ec99905_2545_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e)

private theorem ec99905_2545_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_36 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e)

private theorem ec99905_2545_1_215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_204 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_204 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_204 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2545_1_204 e)

private theorem ec99905_2545_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_204 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2545_1_204 e)

private theorem ec99905_2545_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e) ec99905_2545_1_3 (ec99905_2545_1_69 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e) ec99905_2545_1_3 (ec99905_2545_1_93 e) (ec99905_2545_1_69 e) (ec99905_2545_1_156 e)

private theorem ec99905_2545_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_109 e).1 ((ec99905_2545_1_73 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2545_1_83 (ec99905_2545_1_25 e) ec99905_2545_1_84 (ec99905_2545_1_9 e ec_h0))) (ec99905_2545_1_174 e ec_h0)

private theorem ec99905_2545_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e) ec99905_2545_1_22 (ec99905_2545_1_147 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_211 e ec99905_2545_1_22 (ec99905_2545_1_138 e) (ec99905_2545_1_147 e) (ec99905_2545_1_210 e)

private theorem ec99905_2545_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e) ec99905_2545_1_16 (ec99905_2545_1_146 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_207 e ec99905_2545_1_16 (ec99905_2545_1_138 e) (ec99905_2545_1_146 e) (ec99905_2545_1_208 e)

private theorem ec99905_2545_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e) ec99905_2545_1_2 ec99905_2545_1_63 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_207 e ec99905_2545_1_2 (ec99905_2545_1_107 e) ec99905_2545_1_63 (ec99905_2545_1_261 e)

private theorem ec99905_2545_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e) ec99905_2545_1_0 ec99905_2545_1_61 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_211 e ec99905_2545_1_0 (ec99905_2545_1_107 e) ec99905_2545_1_61 (ec99905_2545_1_260 e)

private theorem ec99905_2545_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e)) (ec99905_2545_1_107 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_36 ec99905_2545_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_202 e ec99905_2545_1_0 (ec99905_2545_1_107 e) ec99905_2545_1_61 (ec99905_2545_1_260 e)

private theorem ec99905_2545_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_124 (ec99905_2545_1_278 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_87 ec99905_2545_1_141 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2545_1_87) (Nat.mul n ec99905_2545_1_141) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_87 ec99905_2545_1_141

private theorem ec99905_2545_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_93 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e) (Nat.add ec99905_2545_1_65 ec99905_2545_1_79) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_93 e) (nat_lit 0) (ec99905_2545_1_24 ec99905_2545_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_2545_1_154 e)) (ec99905_2545_1_155 e ec99905_2545_1_3 (ec99905_2545_1_93 e) (ec99905_2545_1_69 e) (ec99905_2545_1_156 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2545_1_154 e) ec99905_2545_1_65 ec99905_2545_1_79 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2545_1_154 e) ec99905_2545_1_47 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2545_1_154 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_46 e) (nat_lit 0) ec99905_2545_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2545_1_154 e)) (ec99905_2545_1_157 e (nat_lit 1) (ec99905_2545_1_46 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_2545_1_235 e)) (ec99905_2545_1_183 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2545_1_154 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec99905_2545_1_46 e)) (ec99905_2545_1_93 e) ec99905_2545_1_49 ec99905_2545_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2545_1_154 e) (ec99905_2545_1_46 e) ec99905_2545_1_34 (nat_lit 200) (ec99905_2545_1_155 e (nat_lit 1) (ec99905_2545_1_46 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_2545_1_235 e))) (ec99905_2545_1_157 e ec99905_2545_1_3 (ec99905_2545_1_93 e) (ec99905_2545_1_69 e) (ec99905_2545_1_156 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_2545_1_93 e) (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 0) (ec99905_2545_1_101 e))))

private theorem ec99905_2545_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_118 (ec99905_2545_1_276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_118 (ec99905_2545_1_126 e) (ec99905_2545_1_276 e) (ec99905_2545_1_281 e)

private theorem ec99905_2545_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_115 (ec99905_2545_1_275 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_115 (ec99905_2545_1_117 e) (ec99905_2545_1_275 e) (ec99905_2545_1_298 e)

private theorem ec99905_2545_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_110 (ec99905_2545_1_274 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_110 (ec99905_2545_1_45 e) (ec99905_2545_1_274 e) (ec99905_2545_1_299 e)

private theorem ec99905_2545_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (ec99905_2545_1_45 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_110 (ec99905_2545_1_45 e) (ec99905_2545_1_274 e) (ec99905_2545_1_299 e)

private theorem ec99905_2545_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_106 (ec99905_2545_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_106 (ec99905_2545_1_44 e) (ec99905_2545_1_272 e) (ec99905_2545_1_300 e)

private theorem ec99905_2545_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_104 (ec99905_2545_1_266 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_104 (ec99905_2545_1_98 e) (ec99905_2545_1_266 e) (ec99905_2545_1_302 e)

private theorem ec99905_2545_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_99 (ec99905_2545_1_264 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_99 (ec99905_2545_1_128 e) (ec99905_2545_1_264 e) (ec99905_2545_1_303 e)

private theorem ec99905_2545_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_95 (ec99905_2545_1_263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_95 ec99905_2545_1_80 (ec99905_2545_1_263 e) (ec99905_2545_1_304 e)

private theorem ec99905_2545_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_2545_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_2545_1_107 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec99905_2545_1_138 e) (ec99905_2545_1_107 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e) (Nat.add ec99905_2545_1_68 ec99905_2545_1_152) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_138 e) (nat_lit 0) (ec99905_2545_1_41 ec99905_2545_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_2545_1_204 e)) (ec99905_2545_1_205 e ec99905_2545_1_16 (ec99905_2545_1_138 e) (ec99905_2545_1_146 e) (ec99905_2545_1_208 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_2545_1_215 e ec99905_2545_1_68 ec99905_2545_1_152 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2545_1_204 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_107 e) (nat_lit 0) ec99905_2545_1_58 (ec99905_2545_1_216 e) (ec99905_2545_1_206 e ec99905_2545_1_2 (ec99905_2545_1_107 e) ec99905_2545_1_63 (ec99905_2545_1_261 e)) (ec99905_2545_1_105 e).1) (ec99905_2545_1_215 e ec99905_2545_1_64 ec99905_2545_1_116 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2545_1_204 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2545_1_26 (nat_lit 0) ec99905_2545_1_48 (ec99905_2545_1_216 e) (ec99905_2545_1_206 e (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2545_1_269 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2545_1_204 e) (ec99905_2545_1_122 e) (ec99905_2545_1_138 e) ec99905_2545_1_90 ec99905_2545_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2545_1_204 e) (ec99905_2545_1_107 e) ec99905_2545_1_26 ec99905_2545_1_60 ec99905_2545_1_52 (ec99905_2545_1_205 e ec99905_2545_1_2 (ec99905_2545_1_107 e) ec99905_2545_1_63 (ec99905_2545_1_261 e)) (ec99905_2545_1_205 e (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2545_1_269 e))) (ec99905_2545_1_206 e ec99905_2545_1_16 (ec99905_2545_1_138 e) (ec99905_2545_1_146 e) (ec99905_2545_1_208 e)) (ec99905_2545_1_123 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e) (Nat.add ec99905_2545_1_119 ec99905_2545_1_86) (ec99905_2545_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2545_1_107 e)) (ec99905_2545_1_43 ec99905_2545_1_22) (Nat.mul (nat_lit 2) ec99905_2545_1_56) (ec99905_2545_1_202 e ec99905_2545_1_22 (ec99905_2545_1_138 e) (ec99905_2545_1_147 e) (ec99905_2545_1_210 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2545_1_203 e) (ec99905_2545_1_107 e) ec99905_2545_1_56 (nat_lit 2) (ec99905_2545_1_212 e ec99905_2545_1_0 (ec99905_2545_1_107 e) ec99905_2545_1_61 (ec99905_2545_1_260 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2545_1_203 e) ec99905_2545_1_119 ec99905_2545_1_86 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2545_1_203 e) (ec99905_2545_1_138 e) (ec99905_2545_1_122 e) ec99905_2545_1_71 ec99905_2545_1_85 (ec99905_2545_1_212 e ec99905_2545_1_22 (ec99905_2545_1_138 e) (ec99905_2545_1_147 e) (ec99905_2545_1_210 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2545_1_203 e) (ec99905_2545_1_107 e) ec99905_2545_1_26 ec99905_2545_1_57 ec99905_2545_1_51 (ec99905_2545_1_271 e) (ec99905_2545_1_202 e (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_2545_1_270 e))) (ec99905_2545_1_123 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2545_1_203 e) ec99905_2545_1_26 (ec99905_2545_1_107 e) ec99905_2545_1_54 ec99905_2545_1_57 (ec99905_2545_1_212 e (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_2545_1_270 e)) (ec99905_2545_1_271 e) ((ec99905_2545_1_105 e).2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_114 e) (ec99905_2545_1_107 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_2545_1_82 e) (ec99905_2545_1_29 e)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_93 e) (ec99905_2545_1_82 e) (ec99905_2545_1_297 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_2545_1_82 e) (ec99905_2545_1_93 e) (ec99905_2545_1_62 e))) (ec99905_2545_1_174 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_2545_1_107 e) (ec99905_2545_1_114 e) (ec99905_2545_1_91 e)))))))

private theorem ec99905_2545_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_92 ec99905_2545_1_173 → @Eq Real ec99905_2545_1_92 ec99905_2545_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_176 ec99905_2545_1_173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_284 e ec99905_2545_1_80 ec99905_2545_1_92 ec99905_2545_1_176 ec99905_2545_1_173 (ec99905_2545_1_280 e ec99905_2545_1_95 ec99905_2545_1_80 (ec99905_2545_1_263 e) (ec99905_2545_1_304 e))

private theorem ec99905_2545_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_89 ec99905_2545_1_92 (ec99905_2545_1_257 e) (ec99905_2545_1_305 e)

private theorem ec99905_2545_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_89 ec99905_2545_1_92 (ec99905_2545_1_257 e) (ec99905_2545_1_305 e)

private theorem ec99905_2545_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_89 (ec99905_2545_1_257 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_89 ec99905_2545_1_92 (ec99905_2545_1_257 e) (ec99905_2545_1_305 e)

private theorem ec99905_2545_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (ec99905_2545_1_45 e) ec99905_2545_1_184 → @LE.le Real Real.instLE ec99905_2545_1_92 (ec99905_2545_1_45 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_172 ec99905_2545_1_184) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_289 e ec99905_2545_1_92 (ec99905_2545_1_45 e) ec99905_2545_1_172 ec99905_2545_1_184 (ec99905_2545_1_309 e)

private theorem ec99905_2545_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_78 (ec99905_2545_1_254 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_78 (ec99905_2545_1_112 e) (ec99905_2545_1_254 e) (ec99905_2545_1_310 e)

private theorem ec99905_2545_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (ec99905_2545_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_78 (ec99905_2545_1_112 e) (ec99905_2545_1_254 e) (ec99905_2545_1_310 e)

private theorem ec99905_2545_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2545_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_78 (ec99905_2545_1_112 e) (ec99905_2545_1_254 e) (ec99905_2545_1_310 e)

private theorem ec99905_2545_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_97 ec99905_2545_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_112 e) ec99905_2545_1_97) (Nat.add ec99905_2545_1_170 ec99905_2545_1_148) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e (ec99905_2545_1_112 e) ec99905_2545_1_97 ec99905_2545_1_170 ec99905_2545_1_148 (ec99905_2545_1_313 e)

private theorem ec99905_2545_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (ec99905_2545_1_117 e) ec99905_2545_1_187 → @Eq Real (ec99905_2545_1_112 e) (ec99905_2545_1_117 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_169 ec99905_2545_1_187) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e (ec99905_2545_1_112 e) (ec99905_2545_1_117 e) ec99905_2545_1_169 ec99905_2545_1_187 (ec99905_2545_1_314 e)

private theorem ec99905_2545_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_75 (ec99905_2545_1_243 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_75 (ec99905_2545_1_142 e) (ec99905_2545_1_243 e) (ec99905_2545_1_312 e)

private theorem ec99905_2545_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (ec99905_2545_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_75 (ec99905_2545_1_142 e) (ec99905_2545_1_243 e) (ec99905_2545_1_312 e)

private theorem ec99905_2545_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2545_1_142 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_75 (ec99905_2545_1_142 e) (ec99905_2545_1_243 e) (ec99905_2545_1_312 e)

private theorem ec99905_2545_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e) (ec99905_2545_1_317 e)

private theorem ec99905_2545_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_72 (ec99905_2545_1_237 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e) (ec99905_2545_1_317 e)

private theorem ec99905_2545_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e) (ec99905_2545_1_317 e)

private theorem ec99905_2545_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_112 e) ec99905_2545_1_97) ec99905_2545_1_209 → @LE.le Real Real.instLE (ec99905_2545_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_112 e) ec99905_2545_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_165 ec99905_2545_1_209) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_289 e (ec99905_2545_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_112 e) ec99905_2545_1_97) ec99905_2545_1_165 ec99905_2545_1_209 (ec99905_2545_1_319 e)

private theorem ec99905_2545_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_98 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2545_1_45 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_186 ec99905_2545_1_179) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_284 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2545_1_45 e)) (ec99905_2545_1_98 e) ec99905_2545_1_186 ec99905_2545_1_179 (ec99905_2545_1_290 e (ec99905_2545_1_45 e) ec99905_2545_1_185 (nat_lit 2) (ec99905_2545_1_280 e ec99905_2545_1_110 (ec99905_2545_1_45 e) (ec99905_2545_1_274 e) (ec99905_2545_1_299 e))) (ec99905_2545_1_283 e ec99905_2545_1_104 (ec99905_2545_1_98 e) (ec99905_2545_1_266 e) (ec99905_2545_1_302 e))

private theorem ec99905_2545_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_186 ec99905_2545_1_179) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_324 e (ec99905_2545_1_73 e).2.1

private theorem ec99905_2545_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2545_1_13)) (Nat.mul (nat_lit 256) ec99905_2545_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_290 e ec99905_2545_1_13 ec99905_2545_1_164 (nat_lit 256) (ec99905_2545_1_322 e)

private theorem ec99905_2545_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) (Nat.mul (nat_lit 2) ec99905_2545_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_13 ec99905_2545_1_163 (nat_lit 2) (ec99905_2545_1_320 e)

private theorem ec99905_2545_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_98 e) (ec99905_2545_1_44 e))) (Nat.add ec99905_2545_1_180 ec99905_2545_1_182) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2545_1_279 e) (ec99905_2545_1_98 e) (ec99905_2545_1_44 e) ec99905_2545_1_180 ec99905_2545_1_182 (ec99905_2545_1_280 e ec99905_2545_1_104 (ec99905_2545_1_98 e) (ec99905_2545_1_266 e) (ec99905_2545_1_302 e)) (ec99905_2545_1_280 e ec99905_2545_1_106 (ec99905_2545_1_44 e) (ec99905_2545_1_272 e) (ec99905_2545_1_300 e))

private theorem ec99905_2545_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_70 (ec99905_2545_1_224 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_236) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_236 Bool.false (nat_lit 12799) (ec99905_2545_1_325 e)

private theorem ec99905_2545_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_2545_1_87) ec99905_2545_1_150 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2545_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_2545_1_87) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_166 ec99905_2545_1_150) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_289 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2545_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_2545_1_87) ec99905_2545_1_166 ec99905_2545_1_150 (ec99905_2545_1_326 e)

private theorem ec99905_2545_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) ec99905_2545_1_168 → @Eq Real ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) ec99905_2545_1_160 ec99905_2545_1_168 (ec99905_2545_1_331 e)

private theorem ec99905_2545_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e) (ec99905_2545_1_329 e)

private theorem ec99905_2545_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e) (ec99905_2545_1_329 e)

private theorem ec99905_2545_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_59 (ec99905_2545_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e) (ec99905_2545_1_329 e)

private theorem ec99905_2545_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (ec99905_2545_1_128 e) ec99905_2545_1_178 → @Eq Real (ec99905_2545_1_128 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_98 e) (ec99905_2545_1_44 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_233 ec99905_2545_1_178) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_284 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_98 e) (ec99905_2545_1_44 e)) (ec99905_2545_1_128 e) ec99905_2545_1_233 ec99905_2545_1_178 (ec99905_2545_1_328 e)

private theorem ec99905_2545_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_2545_1_12) (Nat.mul (nat_lit 3) ec99905_2545_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_12 ec99905_2545_1_159 (nat_lit 3) (ec99905_2545_1_335 e)

private theorem ec99905_2545_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_50 (ec99905_2545_1_191 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_87 ec99905_2545_1_141 → @Eq Real ec99905_2545_1_12 ec99905_2545_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_158 ec99905_2545_1_141) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e ec99905_2545_1_12 ec99905_2545_1_87 ec99905_2545_1_158 ec99905_2545_1_141 (ec99905_2545_1_336 e)

private theorem ec99905_2545_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_112 e) (ec99905_2545_1_117 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_169 ec99905_2545_1_187) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_316 e (ec99905_2545_1_283 e ec99905_2545_1_115 (ec99905_2545_1_117 e) (ec99905_2545_1_275 e) (ec99905_2545_1_298 e))

private theorem ec99905_2545_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_169 ec99905_2545_1_187) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_344 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_2545_1_107 e) (ec99905_2545_1_114 e) (ec99905_2545_1_91 e))

private theorem ec99905_2545_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_2545_1_92 (ec99905_2545_1_45 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_172 ec99905_2545_1_184) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_311 e (ec99905_2545_1_301 e)

private theorem ec99905_2545_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_172 ec99905_2545_1_184) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_346 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_2545_1_83 (ec99905_2545_1_25 e) (ec99905_2545_1_9 e ec_h0) ec99905_2545_1_84)

private theorem ec99905_2545_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_11 ec99905_2545_1_161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) (Nat.add ec99905_2545_1_162 ec99905_2545_1_161) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e ec99905_2545_1_27 ec99905_2545_1_11 ec99905_2545_1_162 ec99905_2545_1_161 (ec99905_2545_1_339 e)

private theorem ec99905_2545_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_37 ec99905_2545_1_87 (ec99905_2545_1_171 e) (ec99905_2545_1_340 e)

private theorem ec99905_2545_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_37 (ec99905_2545_1_171 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_37 ec99905_2545_1_87 (ec99905_2545_1_171 e) (ec99905_2545_1_340 e)

private theorem ec99905_2545_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_37 ec99905_2545_1_87 (ec99905_2545_1_171 e) (ec99905_2545_1_340 e)

private theorem ec99905_2545_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) ec99905_2545_1_200 → @Eq Real ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) ec99905_2545_1_149 ec99905_2545_1_200 (ec99905_2545_1_342 e)

private theorem ec99905_2545_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_228 Bool.false (nat_lit 12799) (ec99905_2545_1_345 e)

private theorem ec99905_2545_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_229) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_285 e ec99905_2545_1_229 Bool.false (nat_lit 12799) (ec99905_2545_1_347 e ec_h0)

private theorem ec99905_2545_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (ec99905_2545_1_55 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e) (ec99905_2545_1_350 e)

private theorem ec99905_2545_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_18 (ec99905_2545_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e) (ec99905_2545_1_350 e)

private theorem ec99905_2545_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2545_1_55 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e) (ec99905_2545_1_350 e)

private theorem ec99905_2545_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_2545_1_87) (Nat.mul (nat_lit 595) ec99905_2545_1_141) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_294 e (nat_lit 595) (ec99905_2545_1_349 e)

private theorem ec99905_2545_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_2545_1_87) (Nat.mul (nat_lit 1) ec99905_2545_1_141) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_294 e (nat_lit 1) (ec99905_2545_1_349 e)

private theorem ec99905_2545_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2545_1_87)) (Nat.mul (nat_lit 100) ec99905_2545_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_290 e ec99905_2545_1_87 ec99905_2545_1_143 (nat_lit 100) (ec99905_2545_1_351 e)

private theorem ec99905_2545_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_231 ec99905_2545_1_259) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_287 e ec99905_2545_1_231 ec99905_2545_1_259 Bool.false Bool.false (ec99905_2545_1_353 e)

private theorem ec99905_2545_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_7 (ec99905_2545_1_108 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_7 ec99905_2545_1_26 (ec99905_2545_1_108 e) (ec99905_2545_1_356 e)

private theorem ec99905_2545_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_7 ec99905_2545_1_26 (ec99905_2545_1_108 e) (ec99905_2545_1_356 e)

private theorem ec99905_2545_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_7 ec99905_2545_1_26 (ec99905_2545_1_108 e) (ec99905_2545_1_356 e)

private theorem ec99905_2545_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_14 ec99905_2545_1_151 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) (Nat.add ec99905_2545_1_139 ec99905_2545_1_151) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e (ec99905_2545_1_55 e) ec99905_2545_1_14 ec99905_2545_1_139 ec99905_2545_1_151 (ec99905_2545_1_355 e)

private theorem ec99905_2545_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (ec99905_2545_1_45 e) ec99905_2545_1_184 → @LE.le Real Real.instLE (ec99905_2545_1_55 e) (ec99905_2545_1_45 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_137 ec99905_2545_1_184) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_289 e (ec99905_2545_1_55 e) (ec99905_2545_1_45 e) ec99905_2545_1_137 ec99905_2545_1_184 (ec99905_2545_1_357 e)

private theorem ec99905_2545_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2545_1_26) ec99905_2545_1_140 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2545_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2545_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_153 ec99905_2545_1_140) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_286 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2545_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2545_1_26) ec99905_2545_1_153 ec99905_2545_1_140 (ec99905_2545_1_360 e)

private theorem ec99905_2545_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e (nat_lit 1) (ec99905_2545_1_100 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6586800)) (ec99905_2545_1_362 e)

private theorem ec99905_2545_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2545_1_100 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e (nat_lit 1) (ec99905_2545_1_100 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6586800)) (ec99905_2545_1_362 e)

private theorem ec99905_2545_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2545_1_26) (Nat.mul (nat_lit 70) ec99905_2545_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_26 ec99905_2545_1_132 (nat_lit 70) (ec99905_2545_1_363 e)

private theorem ec99905_2545_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2545_1_26)) (Nat.mul (nat_lit 100) ec99905_2545_1_133) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_290 e ec99905_2545_1_26 ec99905_2545_1_133 (nat_lit 100) (ec99905_2545_1_364 e)

private theorem ec99905_2545_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2545_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add (nat_lit 0) ec99905_2545_1_132) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_286 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2545_1_26 (nat_lit 0) ec99905_2545_1_132 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2545_1_279 e)) (ec99905_2545_1_363 e)

private theorem ec99905_2545_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add (nat_lit 0) ec99905_2545_1_132) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_372 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_2545_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_80 ec99905_2545_1_175 → @Eq Real ec99905_2545_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2545_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_136 ec99905_2545_1_175) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_284 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2545_1_26) ec99905_2545_1_80 ec99905_2545_1_136 ec99905_2545_1_175 (ec99905_2545_1_371 e)

private theorem ec99905_2545_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) ec99905_2545_1_193 → @Eq Real (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) ec99905_2545_1_130 ec99905_2545_1_193 (ec99905_2545_1_369 e)

private theorem ec99905_2545_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 1202509)) ec99905_2545_1_135) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_135 Bool.true (nat_lit 1202509) (ec99905_2545_1_373 e)

private theorem ec99905_2545_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_92 ec99905_2545_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_176 ec99905_2545_1_173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_307 e (ec99905_2545_1_308 e)

private theorem ec99905_2545_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_176 ec99905_2545_1_173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_377 e ec99905_2545_1_81.2

private theorem ec99905_2545_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_225) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_225 Bool.false (nat_lit 12799) (ec99905_2545_1_378 e)

private theorem ec99905_2545_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_2545_1_128 e) (ec99905_2545_1_142 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_177 ec99905_2545_1_167) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_286 e (ec99905_2545_1_128 e) (ec99905_2545_1_142 e) ec99905_2545_1_177 ec99905_2545_1_167 (ec99905_2545_1_280 e ec99905_2545_1_99 (ec99905_2545_1_128 e) (ec99905_2545_1_264 e) (ec99905_2545_1_303 e)) (ec99905_2545_1_318 e)

private theorem ec99905_2545_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2545_1_55 e) (ec99905_2545_1_45 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_137 ec99905_2545_1_184) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_366 e (ec99905_2545_1_301 e)

private theorem ec99905_2545_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_137 ec99905_2545_1_184) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_381 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_2545_1_46 e) (ec99905_2545_1_25 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_2545_1_17 e) (ec99905_2545_1_4 e) (ec99905_2545_1_15 e ec_h0).2) (ec99905_2545_1_183 e ec_h0))

private theorem ec99905_2545_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_128 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_98 e) (ec99905_2545_1_44 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_233 ec99905_2545_1_178) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_338 e (ec99905_2545_1_283 e ec99905_2545_1_99 (ec99905_2545_1_128 e) (ec99905_2545_1_264 e) (ec99905_2545_1_303 e))

private theorem ec99905_2545_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_233 ec99905_2545_1_178) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_383 e ((ec99905_2545_1_109 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_2545_1_245 e ec_h0))

private theorem ec99905_2545_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_221) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_285 e ec99905_2545_1_221 Bool.false (nat_lit 12799) (ec99905_2545_1_382 e ec_h0)

private theorem ec99905_2545_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_250) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_285 e ec99905_2545_1_250 Bool.false (nat_lit 12799) (ec99905_2545_1_384 e ec_h0)

private theorem ec99905_2545_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_144 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_222 ec99905_2545_1_144) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_287 e ec99905_2545_1_222 ec99905_2545_1_144 Bool.false Bool.true (ec99905_2545_1_385 e ec_h0)

private theorem ec99905_2545_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_258 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_251 ec99905_2545_1_258) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_287 e ec99905_2545_1_251 ec99905_2545_1_258 Bool.false Bool.true (ec99905_2545_1_386 e ec_h0)

private theorem ec99905_2545_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_44 e) (ec99905_2545_1_100 e)) (Nat.add ec99905_2545_1_181 ec99905_2545_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e (ec99905_2545_1_44 e) (ec99905_2545_1_100 e) ec99905_2545_1_181 ec99905_2545_1_129 (ec99905_2545_1_283 e ec99905_2545_1_106 (ec99905_2545_1_44 e) (ec99905_2545_1_272 e) (ec99905_2545_1_300 e)) (ec99905_2545_1_368 e)

private theorem ec99905_2545_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_126 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_44 e) (ec99905_2545_1_100 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_190 ec99905_2545_1_217) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e (ec99905_2545_1_126 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_44 e) (ec99905_2545_1_100 e)) ec99905_2545_1_190 ec99905_2545_1_217 (ec99905_2545_1_280 e ec99905_2545_1_118 (ec99905_2545_1_126 e) (ec99905_2545_1_276 e) (ec99905_2545_1_281 e)) (ec99905_2545_1_389 e)

private theorem ec99905_2545_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_334 e (ec99905_2545_1_327 e)

private theorem ec99905_2545_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_391 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec99905_2545_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2545_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_136 ec99905_2545_1_175) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_374 e (ec99905_2545_1_283 e ec99905_2545_1_95 ec99905_2545_1_80 (ec99905_2545_1_263 e) (ec99905_2545_1_304 e))

private theorem ec99905_2545_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_136 ec99905_2545_1_175) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_393 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_2545_1_80 ec99905_2545_1_26 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec99905_2545_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_112 e) ec99905_2545_1_97) (Nat.add ec99905_2545_1_170 ec99905_2545_1_148) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_315 e (ec99905_2545_1_359 e)

private theorem ec99905_2545_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_218) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_218 Bool.false (nat_lit 12799) (ec99905_2545_1_392 e)

private theorem ec99905_2545_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_213) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_213 Bool.false (nat_lit 12799) (ec99905_2545_1_394 e)

private theorem ec99905_2545_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_190 ec99905_2545_1_217) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_390 e ((ec99905_2545_1_111 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_2545_1_111 e).1 (ec99905_2545_1_174 e ec_h0) (ec99905_2545_1_297 e ec_h0)))

private theorem ec99905_2545_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) (Nat.add ec99905_2545_1_162 ec99905_2545_1_161) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_348 e (ec99905_2545_1_330 e)

private theorem ec99905_2545_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_238 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_219 ec99905_2545_1_238) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_287 e ec99905_2545_1_219 ec99905_2545_1_238 Bool.false Bool.false (ec99905_2545_1_397 e)

private theorem ec99905_2545_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_248) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_285 e ec99905_2545_1_248 Bool.false (nat_lit 12799) (ec99905_2545_1_398 e ec_h0)

private theorem ec99905_2545_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_234 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_249 ec99905_2545_1_234) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_287 e ec99905_2545_1_249 ec99905_2545_1_234 Bool.false Bool.false (ec99905_2545_1_401 e ec_h0)

private theorem ec99905_2545_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2545_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_2545_1_87) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_166 ec99905_2545_1_150) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_333 e (ec99905_2545_1_358 e)

private theorem ec99905_2545_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_166 ec99905_2545_1_150) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_403 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_2545_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_12 ec99905_2545_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_158 ec99905_2545_1_141) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_343 e (ec99905_2545_1_349 e)

private theorem ec99905_2545_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_158 ec99905_2545_1_141) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_405 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_2545_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_2545_1_201) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_201 Bool.false (nat_lit 99) (ec99905_2545_1_404 e)

private theorem ec99905_2545_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 38399)) ec99905_2545_1_195) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_195 Bool.false (nat_lit 38399) (ec99905_2545_1_406 e)

private theorem ec99905_2545_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) (Nat.add ec99905_2545_1_139 ec99905_2545_1_151) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_365 e (ec99905_2545_1_341 e)

private theorem ec99905_2545_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_232 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_214 ec99905_2545_1_232) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_287 e ec99905_2545_1_214 ec99905_2545_1_232 Bool.false Bool.false (ec99905_2545_1_407 e)

private theorem ec99905_2545_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_198 ec99905_2545_1_220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_287 e ec99905_2545_1_198 ec99905_2545_1_220 Bool.false Bool.false (ec99905_2545_1_408 e)

private theorem ec99905_2545_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2545_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2545_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_153 ec99905_2545_1_140) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_367 e (ec99905_2545_1_370 e)

private theorem ec99905_2545_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_153 ec99905_2545_1_140) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_412 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_2545_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 1106)) ec99905_2545_1_192) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_192 Bool.true (nat_lit 1106) (ec99905_2545_1_413 e)

private theorem ec99905_2545_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_194 ec99905_2545_1_227) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_287 e ec99905_2545_1_194 ec99905_2545_1_227 Bool.true Bool.false (ec99905_2545_1_414 e)

private theorem ec99905_2545_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2545_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_112 e) ec99905_2545_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_165 ec99905_2545_1_209) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_323 e (ec99905_2545_1_395 e)

private theorem ec99905_2545_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_222 ec99905_2545_1_144) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_387 e ec_h0 (ec99905_2545_1_376 e)

private theorem ec99905_2545_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_219 ec99905_2545_1_238) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_400 e (ec99905_2545_1_332 e)

private theorem ec99905_2545_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_253 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_246 ec99905_2545_1_253) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_287 e ec99905_2545_1_246 ec99905_2545_1_253 Bool.true Bool.true (ec99905_2545_1_417 e ec_h0)

private theorem ec99905_2545_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_267 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_256 ec99905_2545_1_267) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_287 e ec99905_2545_1_256 ec99905_2545_1_267 Bool.false Bool.false (ec99905_2545_1_418 e)

private theorem ec99905_2545_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_352 e (ec99905_2545_1_399 e)

private theorem ec99905_2545_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_421 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_2545_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_241) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_285 e ec99905_2545_1_241 Bool.false (nat_lit 12799) (ec99905_2545_1_422 e)

private theorem ec99905_2545_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_214 ec99905_2545_1_232) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_410 e (ec99905_2545_1_354 e ec_h0)

private theorem ec99905_2545_1_425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_165 ec99905_2545_1_209) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_416 e (ec99905_2545_1_306 e ec_h0)

private theorem ec99905_2545_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_375 e (ec99905_2545_1_409 e)

private theorem ec99905_2545_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_426 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_2545_1_93 e) (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) (ec99905_2545_1_101 e) ((by decide +kernel))).1 (ec99905_2545_1_183 e ec_h0))

private theorem ec99905_2545_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_244) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_285 e ec99905_2545_1_244 Bool.false (nat_lit 12799) (ec99905_2545_1_425 e ec_h0)

private theorem ec99905_2545_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_2545_1_230) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_285 e ec99905_2545_1_230 Bool.false (nat_lit 12799) (ec99905_2545_1_427 e ec_h0)

private theorem ec99905_2545_1_430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_240 ec99905_2545_1_242) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_287 e ec99905_2545_1_240 ec99905_2545_1_242 Bool.false Bool.false (ec99905_2545_1_285 e ec99905_2545_1_239 Bool.false (nat_lit 12799) (ec99905_2545_1_291 e (ec99905_2545_1_117 e) (ec99905_2545_1_126 e) ec99905_2545_1_188 ec99905_2545_1_189 (ec99905_2545_1_280 e ec99905_2545_1_115 (ec99905_2545_1_117 e) (ec99905_2545_1_275 e) (ec99905_2545_1_298 e)) (ec99905_2545_1_283 e ec99905_2545_1_118 (ec99905_2545_1_126 e) (ec99905_2545_1_276 e) (ec99905_2545_1_281 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_2545_1_114 e) (ec99905_2545_1_121 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_2545_1_29 e) (ec99905_2545_1_82 e) (ec99905_2545_1_93 e) (ec99905_2545_1_114 e) (ec99905_2545_1_121 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_2545_1_66 e (ec99905_2545_1_82 e)) (ec99905_2545_1_114 e) (ec99905_2545_1_145 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2545_1_29 e) (ec99905_2545_1_82 e) (ec99905_2545_1_77 e) (ec99905_2545_1_113 e) (ec99905_2545_1_145 e) (ec99905_2545_1_33 e) (ec99905_2545_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_2545_1_29 e) ec99905_2545_1_26 (ec99905_2545_1_113 e) (ec99905_2545_1_113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_2545_1_113 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2545_1_82 e) (ec99905_2545_1_29 e) (ec99905_2545_1_113 e) (ec99905_2545_1_77 e) (ec99905_2545_1_145 e) (ec99905_2545_1_88 e) (ec99905_2545_1_33 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_2545_1_29 e) (ec99905_2545_1_113 e) ec99905_2545_1_26 (ec99905_2545_1_113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_2545_1_113 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2545_1_121 e)) (ec99905_2545_1_62 e))))) (ec99905_2545_1_423 e)

private theorem ec99905_2545_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_194 ec99905_2545_1_227) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_415 e (ec99905_2545_1_379 e)

private theorem ec99905_2545_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_198 ec99905_2545_1_220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_411 e (ec99905_2545_1_396 e)

private theorem ec99905_2545_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_255 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_252 ec99905_2545_1_255) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_287 e ec99905_2545_1_252 ec99905_2545_1_255 Bool.false Bool.false (ec99905_2545_1_432 e)

private theorem ec99905_2545_1_434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_231 ec99905_2545_1_259) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_361 e (ec99905_2545_1_430 e)

private theorem ec99905_2545_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_249 ec99905_2545_1_234) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_402 e ec_h0 (ec99905_2545_1_429 e ec_h0)

private theorem ec99905_2545_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_273 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_262 ec99905_2545_1_273) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_287 e ec99905_2545_1_262 ec99905_2545_1_273 Bool.false Bool.true (ec99905_2545_1_435 e ec_h0)

private theorem ec99905_2545_1_437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_246 ec99905_2545_1_253) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_419 e ec_h0 (ec99905_2545_1_431 e)

private theorem ec99905_2545_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_277 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_265 ec99905_2545_1_277) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_287 e ec99905_2545_1_265 ec99905_2545_1_277 Bool.true Bool.false (ec99905_2545_1_437 e ec_h0)

private theorem ec99905_2545_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_252 ec99905_2545_1_255) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_433 e (ec99905_2545_1_424 e ec_h0)

private theorem ec99905_2545_1_440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_293 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_268 ec99905_2545_1_293) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_287 e ec99905_2545_1_268 ec99905_2545_1_293 Bool.false Bool.true (ec99905_2545_1_439 e ec_h0)

private theorem ec99905_2545_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_256 ec99905_2545_1_267) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_420 e (ec99905_2545_1_434 e)

private theorem ec99905_2545_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_265 ec99905_2545_1_277) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_438 e ec_h0 (ec99905_2545_1_441 e)

private theorem ec99905_2545_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) ec99905_2545_1_296 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_295 ec99905_2545_1_296) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_287 e ec99905_2545_1_295 ec99905_2545_1_296 Bool.true Bool.true (ec99905_2545_1_442 e ec_h0)

private theorem ec99905_2545_1_444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2545_1_138 e) (ec99905_2545_1_120 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2545_1_138 e) (ec99905_2545_1_120 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (Nat.add ec99905_2545_1_295 ec99905_2545_1_296) (ec99905_2545_1_443 e ec_h0 (ec99905_2545_1_440 e ec_h0 (ec99905_2545_1_436 e ec_h0 (ec99905_2545_1_388 e ec_h0 (ec99905_2545_1_287 e ec99905_2545_1_226 ec99905_2545_1_247 Bool.true Bool.false (ec99905_2545_1_285 e ec99905_2545_1_223 Bool.true (nat_lit 12799) (ec99905_2545_1_380 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_2545_1_120 e) (ec99905_2545_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_2545_1_138 e) (ec99905_2545_1_120 e) h) (ec99905_2545_1_245 e ec_h0)))) (ec99905_2545_1_428 e ec_h0)))))) ((by decide +kernel))

private theorem ec99905_2639_1_5 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec99905_2639_1_59 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_34) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_2639_1_34

private theorem ec99905_2639_1_60 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_34) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_2639_1_34

private theorem ec99905_2639_1_66 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_34), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 s ec99905_2639_1_34 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_2639_1_34

private theorem ec99905_2639_1_82 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_34) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_2639_1_34

private theorem ec99905_2639_1_86 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2639_1_52 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2639_1_52 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_52 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2639_1_52 e) → @LE.le Real Real.instLE (ec99905_2639_1_52 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_2639_1_52 e)

private theorem ec99905_2639_1_106 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_65) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 108) ec99905_2639_1_65 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec99905_2639_1_65

private theorem ec99905_2639_1_108 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_65), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 s ec99905_2639_1_65 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec99905_2639_1_65

private theorem ec99905_2639_1_110 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_65) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec99905_2639_1_65

private theorem ec99905_2639_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_65) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec99905_2639_1_65

private theorem ec99905_2639_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_65) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec99905_2639_1_65

private theorem ec99905_2639_1_141 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_2639_1_98 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_2639_1_98 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_2639_1_98

private theorem ec99905_2639_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2639_1_52 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) ec99905_2639_1_32)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2639_1_52 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) ec99905_2639_1_32)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) ec99905_2639_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2639_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_52 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2639_1_52 e) → @LE.le Real Real.instLE (ec99905_2639_1_52 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) ec99905_2639_1_32) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_86 e ec99905_2639_1_32 ((by decide +kernel))

private theorem ec99905_2639_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2639_1_52 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) ec99905_2639_1_32)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) ec99905_2639_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2639_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_52 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2639_1_52 e) → @LE.le Real Real.instLE (ec99905_2639_1_52 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) ec99905_2639_1_32) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2639_1_222 e).2

private theorem ec99905_2639_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) ec99905_2639_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2639_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_52 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2639_1_223 e).2.1

private theorem ec99905_2639_1_243 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2639_1_232)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_2639_1_232)) ec99905_2639_1_232) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_2639_1_232

private theorem ec99905_2639_1_246 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_2639_1_232)) ec99905_2639_1_232 :=
  ec99905_2639_1_243.2

private theorem ec99905_2639_1_247 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2639_1_232) :=
  ec99905_2639_1_243.1

private theorem ec99905_2639_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_263 e) m)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_263 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_263 e) m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2639_1_263 e) → @LE.le Real Real.instLE (ec99905_2639_1_263 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast m) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_263 e) m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_2639_1_263 e) m).2.2

private theorem ec99905_2639_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_263 e) m)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_263 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ (ec99905_2639_1_292 e m).1

private theorem ec99905_2639_1_316 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_2639_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_2639_1_49)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_2639_1_232 ec99905_2639_1_49 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec99905_2639_1_342 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_65 d) :=
  ec99905_2639_1_119 ec99905_2639_1_314

private theorem ec99905_2639_1_343 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_314 ec99905_2639_1_65 ec99905_2639_1_314 :=
  ec99905_2639_1_108 ec99905_2639_1_314

private theorem ec99905_2639_1_344 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_314 d t :=
  ec99905_2639_1_112 ec99905_2639_1_314

private theorem ec99905_2639_1_348 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_314) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_65 d) :=
  ec99905_2639_1_110 ec99905_2639_1_314

private theorem ec99905_2639_1_350 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_2639_1_346

private theorem ec99905_2639_1_354 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327

private theorem ec99905_2639_1_355 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327

private theorem ec99905_2639_1_359 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327 ec99905_2639_1_37 ec99905_2639_1_327 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327

private theorem ec99905_2639_1_365 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335

private theorem ec99905_2639_1_366 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335 ec99905_2639_1_39 ec99905_2639_1_335 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335

private theorem ec99905_2639_1_367 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335

private theorem ec99905_2639_1_369 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_363 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_2639_1_363

private theorem ec99905_2639_1_371 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_2639_1_363

private theorem ec99905_2639_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_52 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2639_1_242 (ec99905_2639_1_52 e) ec99905_2639_1_247 (ec99905_2639_1_5 e ec_h0)

private theorem ec99905_2639_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2639_1_242) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_52 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_2639_1_242 (ec99905_2639_1_52 e) (ec99905_2639_1_5 e ec_h0) ec99905_2639_1_247

private theorem ec99905_2639_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_2639_1_384 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_2639_1_384 e))) (ec99905_2639_1_384 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_2639_1_384 e)

private theorem ec99905_2639_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_2639_1_384 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2639_1_387 e).1

private theorem ec99905_2639_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_2639_1_384 e))) (ec99905_2639_1_384 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2639_1_387 e).2

private theorem ec99905_2639_1_403 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_378) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_65 d) :=
  ec99905_2639_1_119 ec99905_2639_1_378

private theorem ec99905_2639_1_405 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_378 d t :=
  ec99905_2639_1_112 ec99905_2639_1_378

private theorem ec99905_2639_1_406 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_378) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_65 d) :=
  ec99905_2639_1_110 ec99905_2639_1_378

private theorem ec99905_2639_1_407 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_378 ec99905_2639_1_65 ec99905_2639_1_378 :=
  ec99905_2639_1_108 ec99905_2639_1_378

private theorem ec99905_2639_1_408 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_2639_1_404

private theorem ec99905_2639_1_409 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_404 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2639_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_2639_1_404

private theorem ec99905_2639_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727636) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727636) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_38 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)

private theorem ec99905_2639_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m) ec99905_2639_1_38 (ec99905_2639_1_396 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)

private theorem ec99905_2639_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727636) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727636) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_38 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)

private theorem ec99905_2639_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_411 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_411 e m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_411 e m) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2639_1_411 e m)

private theorem ec99905_2639_1_415 :
    @LE.le Real Real.instLE ec99905_2639_1_232 ec99905_2639_1_257 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2639_1_257 ec99905_2639_1_232 ec99905_2639_1_246

private theorem ec99905_2639_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_81 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e)

private theorem ec99905_2639_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e) ec99905_2639_1_81 (ec99905_2639_1_401 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e)

private theorem ec99905_2639_1_425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_81 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e)

private theorem ec99905_2639_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e)

private theorem ec99905_2639_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_420 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_420 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_420 e)

private theorem ec99905_2639_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e) ec99905_2639_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2639_1_223 e).1 (ec99905_2639_1_385 e ec_h0)

private theorem ec99905_2639_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_82 (ec99905_2639_1_422 e m)

private theorem ec99905_2639_1_437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m) ec99905_2639_1_34 (ec99905_2639_1_422 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_66 (ec99905_2639_1_422 e m)

private theorem ec99905_2639_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_60 (ec99905_2639_1_422 e m)

private theorem ec99905_2639_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2639_1_258 e) ec99905_2639_1_256) (ec99905_2639_1_258 e) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_2639_1_258 e) ec99905_2639_1_256 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec99905_2639_1_238 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec99905_2639_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_451 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_451 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_82 (ec99905_2639_1_451 e)

private theorem ec99905_2639_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_451 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_451 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_60 (ec99905_2639_1_451 e)

private theorem ec99905_2639_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_451 e) ec99905_2639_1_34 (ec99905_2639_1_451 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_66 (ec99905_2639_1_451 e)

private theorem ec99905_2639_1_466 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_314 ec99905_2639_1_40 ec99905_2639_1_241 :=
  ec99905_2639_1_344 ec99905_2639_1_40 ec99905_2639_1_24 ec99905_2639_1_241 ec99905_2639_1_343

private theorem ec99905_2639_1_475 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327 ec99905_2639_1_10 ec99905_2639_1_178 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327 ec99905_2639_1_10 ec99905_2639_1_232 ec99905_2639_1_178 ec99905_2639_1_359

private theorem ec99905_2639_1_478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_61 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)

private theorem ec99905_2639_1_479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)

private theorem ec99905_2639_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) ec99905_2639_1_61 (ec99905_2639_1_470 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)

private theorem ec99905_2639_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_61 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)

private theorem ec99905_2639_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_481 e m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_481 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_481 e m)

private theorem ec99905_2639_1_485 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335 ec99905_2639_1_23 ec99905_2639_1_166 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335 ec99905_2639_1_23 ec99905_2639_1_252 ec99905_2639_1_166 ec99905_2639_1_366

private theorem ec99905_2639_1_486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_481 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_481 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_481 e m)

private theorem ec99905_2639_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_481 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_481 e m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_481 e m) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2639_1_481 e m)

private theorem ec99905_2639_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_132 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e)

private theorem ec99905_2639_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e)

private theorem ec99905_2639_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e) ec99905_2639_1_132 (ec99905_2639_1_472 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e)

private theorem ec99905_2639_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_132 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e)

private theorem ec99905_2639_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_491 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_491 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_491 e)

private theorem ec99905_2639_1_494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_491 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_491 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_491 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_491 e)

private theorem ec99905_2639_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_491 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_491 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_491 e)

private theorem ec99905_2639_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_491 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_491 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2639_1_491 e)

private theorem ec99905_2639_1_501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e) ec99905_2639_1_72 (ec99905_2639_1_497 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e)

private theorem ec99905_2639_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e)

private theorem ec99905_2639_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e)

private theorem ec99905_2639_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_79 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e)

private theorem ec99905_2639_1_505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e)

private theorem ec99905_2639_1_506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e)

private theorem ec99905_2639_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e) ec99905_2639_1_79 (ec99905_2639_1_499 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e)

private theorem ec99905_2639_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_79 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e)

private theorem ec99905_2639_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e)

private theorem ec99905_2639_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e)

private theorem ec99905_2639_1_513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e) ec99905_2639_1_80 (ec99905_2639_1_498 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e)

private theorem ec99905_2639_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e)

private theorem ec99905_2639_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_514 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_514 e)

private theorem ec99905_2639_1_517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_510 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_510 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_510 e)

private theorem ec99905_2639_1_518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_514 e)

private theorem ec99905_2639_1_519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_509 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_509 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_509 e)

private theorem ec99905_2639_1_520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_509 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_509 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2639_1_509 e)

private theorem ec99905_2639_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_510 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_510 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_510 e)

private theorem ec99905_2639_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_509 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_509 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_509 e)

private theorem ec99905_2639_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_510 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_510 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_510 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2639_1_510 e)

private theorem ec99905_2639_1_524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_509 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_509 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_509 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2639_1_509 e)

private theorem ec99905_2639_1_525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_510 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_510 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2639_1_510 e)

private theorem ec99905_2639_1_527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_491 e) ec99905_2639_1_49 ec99905_2639_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_491 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2639_1_49) (Nat.mul n ec99905_2639_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_493 e ec99905_2639_1_49 ec99905_2639_1_159

private theorem ec99905_2639_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_2639_1_388 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec99905_2639_1_258 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_2639_1_388 e) (ec99905_2639_1_258 e) Bool.false (nat_lit 1) (nat_lit 1) (ec99905_2639_1_441 e)

private theorem ec99905_2639_1_529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_509 e) ec99905_2639_1_49 ec99905_2639_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_509 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2639_1_49) (Nat.mul n ec99905_2639_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_522 e ec99905_2639_1_49 ec99905_2639_1_125

private theorem ec99905_2639_1_530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_510 e) ec99905_2639_1_49 ec99905_2639_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_510 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2639_1_49) (Nat.mul n ec99905_2639_1_140) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_517 e ec99905_2639_1_49 ec99905_2639_1_140

private theorem ec99905_2639_1_532 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_378 ec99905_2639_1_40 ec99905_2639_1_244 :=
  ec99905_2639_1_405 ec99905_2639_1_40 ec99905_2639_1_252 ec99905_2639_1_244 ec99905_2639_1_407

private theorem ec99905_2639_1_533 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_314 ec99905_2639_1_18 ec99905_2639_1_179 :=
  ec99905_2639_1_344 ec99905_2639_1_18 ec99905_2639_1_28 ec99905_2639_1_179 ec99905_2639_1_466

private theorem ec99905_2639_1_535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m) ec99905_2639_1_2 ec99905_2639_1_184 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m) ec99905_2639_1_2 (ec99905_2639_1_336 e m) ec99905_2639_1_184 (ec99905_2639_1_412 e m)

private theorem ec99905_2639_1_537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e) ec99905_2639_1_30 (ec99905_2639_1_271 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_426 e ec99905_2639_1_30 (ec99905_2639_1_277 e) (ec99905_2639_1_271 e) (ec99905_2639_1_423 e)

private theorem ec99905_2639_1_541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @Eq Real (ec99905_2639_1_332 e m) (ec99905_2639_1_255 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_2639_1_26 m) (ec99905_2639_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2639_1_88 e)) (ec99905_2639_1_332 e m) (ec99905_2639_1_255 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2639_1_332 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_2639_1_26 m) (nat_lit 2) (ec99905_2639_1_88 e) (ec99905_2639_1_235 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2639_1_235 e m))) (ec99905_2639_1_86 e ec99905_2639_1_43 ((by decide +kernel))).2.2.1

private theorem ec99905_2639_1_542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m) ec99905_2639_1_14 (ec99905_2639_1_349 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_59 (ec99905_2639_1_422 e m) ec99905_2639_1_14 (ec99905_2639_1_235 e m) (ec99905_2639_1_349 e m) (ec99905_2639_1_437 e m)

private theorem ec99905_2639_1_545 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2639_1_65 ec99905_2639_1_378 ec99905_2639_1_18 ec99905_2639_1_179 :=
  ec99905_2639_1_405 ec99905_2639_1_18 ec99905_2639_1_24 ec99905_2639_1_179 ec99905_2639_1_532

private theorem ec99905_2639_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)) ec99905_2639_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_38 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_410 e m (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727636)) (ec99905_2639_1_535 e m)

private theorem ec99905_2639_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_451 e) ec99905_2639_1_14 (ec99905_2639_1_300 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_59 (ec99905_2639_1_451 e) ec99905_2639_1_14 (ec99905_2639_1_388 e) (ec99905_2639_1_300 e) (ec99905_2639_1_461 e)

private theorem ec99905_2639_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e) ec99905_2639_1_19 ec99905_2639_1_148 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_426 e ec99905_2639_1_19 (ec99905_2639_1_88 e) ec99905_2639_1_148 (ec99905_2639_1_537 e)

private theorem ec99905_2639_1_555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) ec99905_2639_1_202 (ec99905_2639_1_553 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)

private theorem ec99905_2639_1_556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_202 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)

private theorem ec99905_2639_1_557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_202 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)

private theorem ec99905_2639_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)

private theorem ec99905_2639_1_559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_554 e m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_554 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_554 e m)

private theorem ec99905_2639_1_560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_554 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_554 e m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2639_1_554 e m)

private theorem ec99905_2639_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2639_1_554 e m)

private theorem ec99905_2639_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_554 e m)

private theorem ec99905_2639_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_554 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_554 e m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2639_1_554 e m)

private theorem ec99905_2639_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) ec99905_2639_1_33 (ec99905_2639_1_431 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_479 e m ec99905_2639_1_33 (ec99905_2639_1_336 e m) (ec99905_2639_1_431 e) (ec99905_2639_1_480 e m)

private theorem ec99905_2639_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e) ec99905_2639_1_77 (ec99905_2639_1_390 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_489 e ec99905_2639_1_77 (ec99905_2639_1_399 e) (ec99905_2639_1_390 e) (ec99905_2639_1_490 e)

private theorem ec99905_2639_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_279 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_279 (ec99905_2639_1_565 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (ec99905_2639_1_88 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_88 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_578 e m (ec99905_2639_1_88 e)

private theorem ec99905_2639_1_583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e) ec99905_2639_1_44 (ec99905_2639_1_430 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_503 e ec99905_2639_1_44 (ec99905_2639_1_399 e) (ec99905_2639_1_430 e) (ec99905_2639_1_513 e)

private theorem ec99905_2639_1_584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e) ec99905_2639_1_41 (ec99905_2639_1_432 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_515 e ec99905_2639_1_41 (ec99905_2639_1_394 e) (ec99905_2639_1_432 e) (ec99905_2639_1_507 e)

private theorem ec99905_2639_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e) ec99905_2639_1_29 (ec99905_2639_1_434 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_506 e ec99905_2639_1_29 (ec99905_2639_1_388 e) (ec99905_2639_1_434 e) (ec99905_2639_1_501 e)

private theorem ec99905_2639_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) ec99905_2639_1_49 ec99905_2639_1_290 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2639_1_49) (Nat.mul n ec99905_2639_1_290) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_577 e m ec99905_2639_1_49 ec99905_2639_1_290

private theorem ec99905_2639_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) ec99905_2639_1_252 ec99905_2639_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2639_1_252) (Nat.mul n ec99905_2639_1_317) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_577 e m ec99905_2639_1_252 ec99905_2639_1_317

private theorem ec99905_2639_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e) ec99905_2639_1_35 ec99905_2639_1_239 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_489 e ec99905_2639_1_35 (ec99905_2639_1_277 e) ec99905_2639_1_239 (ec99905_2639_1_567 e)

private theorem ec99905_2639_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) ec99905_2639_1_3 ec99905_2639_1_183 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_479 e m ec99905_2639_1_3 (ec99905_2639_1_391 e) ec99905_2639_1_183 (ec99905_2639_1_566 e m)

private theorem ec99905_2639_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e) ec99905_2639_1_7 ec99905_2639_1_160 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_503 e ec99905_2639_1_7 (ec99905_2639_1_388 e) ec99905_2639_1_160 (ec99905_2639_1_583 e)

private theorem ec99905_2639_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e) ec99905_2639_1_11 ec99905_2639_1_146 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_515 e ec99905_2639_1_11 (ec99905_2639_1_391 e) ec99905_2639_1_146 (ec99905_2639_1_584 e)

private theorem ec99905_2639_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e) ec99905_2639_1_16 ec99905_2639_1_165 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_506 e ec99905_2639_1_16 (ec99905_2639_1_394 e) ec99905_2639_1_165 (ec99905_2639_1_585 e)

private theorem ec99905_2639_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e) ec99905_2639_1_21 ec99905_2639_1_172 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_489 e ec99905_2639_1_21 ec99905_2639_1_28 ec99905_2639_1_172 (ec99905_2639_1_590 e)

private theorem ec99905_2639_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e)) ec99905_2639_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_80 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_505 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 787218472)) (ec99905_2639_1_592 e)

private theorem ec99905_2639_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e)) ec99905_2639_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_79 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_504 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335286009876)) (ec99905_2639_1_593 e)

private theorem ec99905_2639_1_599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e)) ec99905_2639_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_132 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_492 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12120)) (ec99905_2639_1_595 e)

private theorem ec99905_2639_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) ec99905_2639_1_169 (ec99905_2639_1_543 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_558 e m ec99905_2639_1_169 (ec99905_2639_1_388 e) (ec99905_2639_1_543 e m) (ec99905_2639_1_555 e m)

private theorem ec99905_2639_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_270 (ec99905_2639_1_564 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_270 (ec99905_2639_1_265 e) (ec99905_2639_1_564 e m) (ec99905_2639_1_571 e m)

private theorem ec99905_2639_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) ec99905_2639_1_137 (ec99905_2639_1_526 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_558 e m ec99905_2639_1_137 (ec99905_2639_1_394 e) (ec99905_2639_1_526 e m) (ec99905_2639_1_600 e m)

private theorem ec99905_2639_1_603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) ec99905_2639_1_75 (ec99905_2639_1_474 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_558 e m ec99905_2639_1_75 (ec99905_2639_1_235 e m) (ec99905_2639_1_474 e m) (ec99905_2639_1_602 e m)

private theorem ec99905_2639_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_248 (ec99905_2639_1_548 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_248 (ec99905_2639_1_240 e) (ec99905_2639_1_548 e m) (ec99905_2639_1_601 e m)

private theorem ec99905_2639_1_605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) ec99905_2639_1_31 (ec99905_2639_1_453 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_558 e m ec99905_2639_1_31 (ec99905_2639_1_258 e) (ec99905_2639_1_453 e m) (ec99905_2639_1_603 e m)

private theorem ec99905_2639_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_388 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_451 e) ec99905_2639_1_309 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_388 e) (nat_lit 0) ec99905_2639_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_2639_1_459 e)) (ec99905_2639_1_458 e ec99905_2639_1_14 (ec99905_2639_1_388 e) (ec99905_2639_1_300 e) (ec99905_2639_1_461 e)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_459 e) ec99905_2639_1_134 ec99905_2639_1_233 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2639_1_459 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_258 e) (nat_lit 0) ec99905_2639_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2639_1_459 e)) (ec99905_2639_1_460 e (nat_lit 1) (ec99905_2639_1_258 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2639_1_549 e)) ((ec99905_2639_1_222 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_2639_1_8 e)).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2639_1_459 e) (ec99905_2639_1_258 e) (ec99905_2639_1_397 e) ec99905_2639_1_73 ec99905_2639_1_181 (ec99905_2639_1_458 e (nat_lit 1) (ec99905_2639_1_258 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2639_1_549 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_459 e) (ec99905_2639_1_388 e) ec99905_2639_1_114 (nat_lit 2) (ec99905_2639_1_460 e ec99905_2639_1_14 (ec99905_2639_1_388 e) (ec99905_2639_1_300 e) (ec99905_2639_1_461 e))) (ec99905_2639_1_528 e)))

private theorem ec99905_2639_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_236 (ec99905_2639_1_544 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_236 ec99905_2639_1_232 (ec99905_2639_1_544 e m) (ec99905_2639_1_604 e m)

private theorem ec99905_2639_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) ec99905_2639_1_22 (ec99905_2639_1_372 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_558 e m ec99905_2639_1_22 (ec99905_2639_1_332 e m) (ec99905_2639_1_372 e m) (ec99905_2639_1_605 e m)

private theorem ec99905_2639_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_228 (ec99905_2639_1_539 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_228 (ec99905_2639_1_142 e) (ec99905_2639_1_539 e m) (ec99905_2639_1_607 e m)

private theorem ec99905_2639_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_217 (ec99905_2639_1_531 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_217 ec99905_2639_1_257 (ec99905_2639_1_531 e m) (ec99905_2639_1_609 e m)

private theorem ec99905_2639_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_196 (ec99905_2639_1_477 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_196 (ec99905_2639_1_251 e m) (ec99905_2639_1_477 e m) (ec99905_2639_1_610 e m)

private theorem ec99905_2639_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_153 (ec99905_2639_1_449 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_153 (ec99905_2639_1_277 e) (ec99905_2639_1_449 e m) (ec99905_2639_1_611 e m)

private theorem ec99905_2639_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_131 (ec99905_2639_1_424 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_131 (ec99905_2639_1_53 m) (ec99905_2639_1_424 e) (ec99905_2639_1_612 e m)

private theorem ec99905_2639_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_70 ec99905_2639_1_379 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_70 (ec99905_2639_1_88 e) ec99905_2639_1_379 (ec99905_2639_1_613 e m)

private theorem ec99905_2639_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) (ec99905_2639_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279 ec99905_2639_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_572 e m ec99905_2639_1_70 (ec99905_2639_1_88 e) ec99905_2639_1_379 (ec99905_2639_1_613 e m)

private theorem ec99905_2639_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) ec99905_2639_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279 ec99905_2639_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_572 e m ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245 (ec99905_2639_1_614 e m)

private theorem ec99905_2639_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_45 ec99905_2639_1_245 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245 (ec99905_2639_1_614 e m)

private theorem ec99905_2639_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_0 ec99905_2639_1_170 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_0 ec99905_2639_1_25 ec99905_2639_1_170 (ec99905_2639_1_617 e m)

private theorem ec99905_2639_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) ec99905_2639_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_572 e m (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1425961000)) (ec99905_2639_1_618 e m)

private theorem ec99905_2639_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) ec99905_2639_1_500 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) (Nat.add ec99905_2639_1_456 ec99905_2639_1_500) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_562 e m ec99905_2639_1_456 ec99905_2639_1_500 Bool.false Bool.true (ec99905_2639_1_562 e m ec99905_2639_1_389 ec99905_2639_1_331 Bool.false Bool.false (ec99905_2639_1_561 e m ec99905_2639_1_382 Bool.false (nat_lit 1) (ec99905_2639_1_560 e m (ec99905_2639_1_388 e) (ec99905_2639_1_394 e) ec99905_2639_1_281 ec99905_2639_1_260 (ec99905_2639_1_557 e m ec99905_2639_1_169 (ec99905_2639_1_388 e) (ec99905_2639_1_543 e m) (ec99905_2639_1_555 e m)) (ec99905_2639_1_556 e m ec99905_2639_1_137 (ec99905_2639_1_394 e) (ec99905_2639_1_526 e m) (ec99905_2639_1_600 e m)) (ec99905_2639_1_393 e))) (ec99905_2639_1_561 e m ec99905_2639_1_321 Bool.false (nat_lit 1) (ec99905_2639_1_563 e m (ec99905_2639_1_345 e m) (ec99905_2639_1_332 e m) ec99905_2639_1_210 ec99905_2639_1_226 (ec99905_2639_1_557 e m (nat_lit 1) (ec99905_2639_1_345 e m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec99905_2639_1_608 e m)) (ec99905_2639_1_556 e m ec99905_2639_1_22 (ec99905_2639_1_332 e m) (ec99905_2639_1_372 e m) (ec99905_2639_1_605 e m)) (ec99905_2639_1_294 e m))))

private theorem ec99905_2639_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @Eq Real ec99905_2639_1_232 ec99905_2639_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_304 ec99905_2639_1_373) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_574 e m ec99905_2639_1_98 ec99905_2639_1_232 ec99905_2639_1_304 ec99905_2639_1_373 (ec99905_2639_1_573 e m ec99905_2639_1_49 ec99905_2639_1_286 (nat_lit 100) (ec99905_2639_1_570 e m (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1425961000)) (ec99905_2639_1_618 e m))) (ec99905_2639_1_572 e m ec99905_2639_1_236 ec99905_2639_1_232 (ec99905_2639_1_544 e m) (ec99905_2639_1_604 e m))

private theorem ec99905_2639_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_304 ec99905_2639_1_373) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_621 e m ec99905_2639_1_316

private theorem ec99905_2639_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.mul (Nat.succ (nat_lit 3276774)) ec99905_2639_1_443) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_581 e m ec99905_2639_1_443 Bool.false (nat_lit 3276774) (ec99905_2639_1_576 e m ec99905_2639_1_257 (ec99905_2639_1_88 e) ec99905_2639_1_353 ec99905_2639_1_323 (ec99905_2639_1_570 e m ec99905_2639_1_217 ec99905_2639_1_257 (ec99905_2639_1_531 e m) (ec99905_2639_1_609 e m)) (ec99905_2639_1_615 e m) (ec99905_2639_1_386 e ec_h0))

private theorem ec99905_2639_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.mul (Nat.succ (nat_lit 3276774)) ec99905_2639_1_442) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_581 e m ec99905_2639_1_442 Bool.false (nat_lit 3276774) (ec99905_2639_1_622 e m)

private theorem ec99905_2639_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) ec99905_2639_1_468 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_445 ec99905_2639_1_468) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_445 ec99905_2639_1_468 Bool.false Bool.true (ec99905_2639_1_623 e ec_h0 m)

private theorem ec99905_2639_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_251 e m) ec99905_2639_1_261) (Nat.add ec99905_2639_1_341 ec99905_2639_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_578 e m (ec99905_2639_1_251 e m) ec99905_2639_1_261 ec99905_2639_1_341 ec99905_2639_1_322 (ec99905_2639_1_572 e m ec99905_2639_1_196 (ec99905_2639_1_251 e m) (ec99905_2639_1_477 e m) (ec99905_2639_1_610 e m)) (ec99905_2639_1_587 e m (nat_lit 2) (ec99905_2639_1_616 e m))

private theorem ec99905_2639_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @Eq Real (ec99905_2639_1_277 e) (ec99905_2639_1_145 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_328 ec99905_2639_1_333) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_574 e m (ec99905_2639_1_145 e) (ec99905_2639_1_277 e) ec99905_2639_1_328 ec99905_2639_1_333 (ec99905_2639_1_573 e m (ec99905_2639_1_88 e) ec99905_2639_1_320 (nat_lit 3) (ec99905_2639_1_570 e m ec99905_2639_1_70 (ec99905_2639_1_88 e) ec99905_2639_1_379 (ec99905_2639_1_613 e m))) (ec99905_2639_1_572 e m ec99905_2639_1_153 (ec99905_2639_1_277 e) (ec99905_2639_1_449 e m) (ec99905_2639_1_611 e m))

private theorem ec99905_2639_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_328 ec99905_2639_1_333) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_627 e m (ec99905_2639_1_229 e)

private theorem ec99905_2639_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.mul (Nat.succ (nat_lit 1638399)) ec99905_2639_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_581 e m ec99905_2639_1_439 Bool.false (nat_lit 1638399) (ec99905_2639_1_628 e m)

private theorem ec99905_2639_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) ec99905_2639_1_538 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_444 ec99905_2639_1_538) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_444 ec99905_2639_1_538 Bool.false Bool.true (ec99905_2639_1_629 e m)

private theorem ec99905_2639_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_88 e) ec99905_2639_1_25) (Nat.add ec99905_2639_1_323 ec99905_2639_1_307) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_582 e m ec99905_2639_1_25 ec99905_2639_1_323 ec99905_2639_1_307 (ec99905_2639_1_615 e m) (ec99905_2639_1_572 e m ec99905_2639_1_0 ec99905_2639_1_25 ec99905_2639_1_170 (ec99905_2639_1_617 e m))

private theorem ec99905_2639_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_88 e) ec99905_2639_1_85) (Nat.add ec99905_2639_1_323 ec99905_2639_1_302) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_582 e m ec99905_2639_1_85 ec99905_2639_1_323 ec99905_2639_1_302 (ec99905_2639_1_615 e m) (ec99905_2639_1_586 e m (nat_lit 1048576) (ec99905_2639_1_619 e m))

private theorem ec99905_2639_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @Eq Real (ec99905_2639_1_251 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_53 m) (ec99905_2639_1_142 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_339 ec99905_2639_1_447) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_575 e m (ec99905_2639_1_251 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_53 m) (ec99905_2639_1_142 e)) ec99905_2639_1_339 ec99905_2639_1_447 (ec99905_2639_1_570 e m ec99905_2639_1_196 (ec99905_2639_1_251 e m) (ec99905_2639_1_477 e m) (ec99905_2639_1_610 e m)) (ec99905_2639_1_578 e m (ec99905_2639_1_53 m) (ec99905_2639_1_142 e) ec99905_2639_1_330 ec99905_2639_1_362 (ec99905_2639_1_572 e m ec99905_2639_1_131 (ec99905_2639_1_53 m) (ec99905_2639_1_424 e) (ec99905_2639_1_612 e m)) (ec99905_2639_1_572 e m ec99905_2639_1_228 (ec99905_2639_1_142 e) (ec99905_2639_1_539 e m) (ec99905_2639_1_607 e m)))

private theorem ec99905_2639_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2639_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_2639_1_252) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_315 ec99905_2639_1_325) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_576 e m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2639_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_2639_1_252) ec99905_2639_1_315 ec99905_2639_1_325 (ec99905_2639_1_573 e m ec99905_2639_1_25 ec99905_2639_1_301 (nat_lit 256) (ec99905_2639_1_570 e m ec99905_2639_1_0 ec99905_2639_1_25 ec99905_2639_1_170 (ec99905_2639_1_617 e m))) (ec99905_2639_1_587 e m (nat_lit 406) (ec99905_2639_1_616 e m))

private theorem ec99905_2639_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_315 ec99905_2639_1_325) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_634 e m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_2639_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @Eq Real (ec99905_2639_1_265 e) (ec99905_2639_1_109 e ec99905_2639_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_380 ec99905_2639_1_417) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_575 e m (ec99905_2639_1_265 e) (ec99905_2639_1_109 e ec99905_2639_1_25) ec99905_2639_1_380 ec99905_2639_1_417 (ec99905_2639_1_570 e m ec99905_2639_1_270 (ec99905_2639_1_265 e) (ec99905_2639_1_564 e m) (ec99905_2639_1_571 e m)) (ec99905_2639_1_631 e m)

private theorem ec99905_2639_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @LT.lt Real Real.instLT ec99905_2639_1_267 ec99905_2639_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_324 ec99905_2639_1_308) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_579 e m ec99905_2639_1_267 ec99905_2639_1_92 ec99905_2639_1_324 ec99905_2639_1_308 (ec99905_2639_1_573 e m ec99905_2639_1_252 ec99905_2639_1_313 (nat_lit 100) (ec99905_2639_1_570 e m ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245 (ec99905_2639_1_614 e m))) (ec99905_2639_1_586 e m (nat_lit 70) (ec99905_2639_1_619 e m))

private theorem ec99905_2639_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_324 ec99905_2639_1_308) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_637 e m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_2639_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_380 ec99905_2639_1_417) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_636 e m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_2639_1_253 e) (ec99905_2639_1_52 e) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_2639_1_99 (ec99905_2639_1_52 e) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2639_1_32)) ((by decide +kernel))).1 (ec99905_2639_1_385 e ec_h0))

private theorem ec99905_2639_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.mul (Nat.succ (nat_lit 6399)) ec99905_2639_1_421) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_581 e m ec99905_2639_1_421 Bool.false (nat_lit 6399) (ec99905_2639_1_635 e m)

private theorem ec99905_2639_1_641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.mul (Nat.succ (nat_lit 58751)) ec99905_2639_1_418) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_581 e m ec99905_2639_1_418 Bool.true (nat_lit 58751) (ec99905_2639_1_638 e m)

private theorem ec99905_2639_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.mul (Nat.succ (nat_lit 1638399)) ec99905_2639_1_469) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_581 e m ec99905_2639_1_469 Bool.false (nat_lit 1638399) (ec99905_2639_1_639 e ec_h0 m)

private theorem ec99905_2639_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_491 e) (Nat.add ec99905_2639_1_319 ec99905_2639_1_448) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2639_1_494 e ec99905_2639_1_319 ec99905_2639_1_448 Bool.false Bool.true (ec99905_2639_1_496 e ec99905_2639_1_303 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2639_1_491 e) ec99905_2639_1_100 (ec99905_2639_1_277 e) ec99905_2639_1_197 ec99905_2639_1_213 (ec99905_2639_1_495 e ec99905_2639_1_49 ec99905_2639_1_147 (nat_lit 300) (ec99905_2639_1_488 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12120)) (ec99905_2639_1_595 e))) (ec99905_2639_1_492 e ec99905_2639_1_35 (ec99905_2639_1_277 e) ec99905_2639_1_239 (ec99905_2639_1_567 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e) (Nat.add ec99905_2639_1_282 ec99905_2639_1_288) ec99905_2639_1_100 (ec99905_2639_1_277 e) (Nat.mul (nat_lit 300) ec99905_2639_1_113) (ec99905_2639_1_102 ec99905_2639_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_420 e) ec99905_2639_1_49 ec99905_2639_1_113 (nat_lit 300) (ec99905_2639_1_419 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_2639_1_552 e))) (ec99905_2639_1_425 e ec99905_2639_1_30 (ec99905_2639_1_277 e) (ec99905_2639_1_271 e) (ec99905_2639_1_423 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_420 e) ec99905_2639_1_282 ec99905_2639_1_288 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2639_1_420 e) ec99905_2639_1_269 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2639_1_420 e) ec99905_2639_1_98 (ec99905_2639_1_88 e) ec99905_2639_1_161 ec99905_2639_1_149 (ec99905_2639_1_427 e ec99905_2639_1_49 ec99905_2639_1_115 (nat_lit 100) (ec99905_2639_1_425 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_2639_1_552 e))) (ec99905_2639_1_419 e ec99905_2639_1_19 (ec99905_2639_1_88 e) ec99905_2639_1_148 (ec99905_2639_1_537 e)) (ec99905_2639_1_141 ec99905_2639_1_257 (ec99905_2639_1_88 e) (ec99905_2639_1_141 ec99905_2639_1_232 ec99905_2639_1_257 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2639_1_232 ec99905_2639_1_98 ec99905_2639_1_316) ec99905_2639_1_415) (ec99905_2639_1_386 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2639_1_420 e) (ec99905_2639_1_145 e) (ec99905_2639_1_277 e) ec99905_2639_1_195 ec99905_2639_1_190 (ec99905_2639_1_427 e (ec99905_2639_1_88 e) ec99905_2639_1_174 (nat_lit 3) (ec99905_2639_1_425 e ec99905_2639_1_19 (ec99905_2639_1_88 e) ec99905_2639_1_148 (ec99905_2639_1_537 e))) (ec99905_2639_1_419 e ec99905_2639_1_30 (ec99905_2639_1_277 e) (ec99905_2639_1_271 e) (ec99905_2639_1_423 e)) (ec99905_2639_1_229 e)))))) (ec99905_2639_1_494 e ec99905_2639_1_310 ec99905_2639_1_383 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2639_1_491 e) ec99905_2639_1_128 ec99905_2639_1_56 ec99905_2639_1_194 ec99905_2639_1_215 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_2639_1_491 e) ec99905_2639_1_104 ec99905_2639_1_194 (ec99905_2639_1_527 e (nat_lit 7) (ec99905_2639_1_599 e))) (ec99905_2639_1_493 e ec99905_2639_1_28 ec99905_2639_1_201 (nat_lit 10) (ec99905_2639_1_492 e ec99905_2639_1_21 ec99905_2639_1_28 ec99905_2639_1_172 (ec99905_2639_1_590 e))) (ec99905_2639_1_106 ec99905_2639_1_314 (ec99905_2639_1_298 ec99905_2639_1_299) ec99905_2639_1_128 ec99905_2639_1_56 ec99905_2639_1_152 (Nat.mul (nat_lit 10) ec99905_2639_1_150) (ec99905_2639_1_350 ec99905_2639_1_49 ec99905_2639_1_139 (nat_lit 7) (ec99905_2639_1_342 (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99905_2639_1_533)) (ec99905_2639_1_350 ec99905_2639_1_28 ec99905_2639_1_150 (nat_lit 10) (ec99905_2639_1_342 ec99905_2639_1_18 ec99905_2639_1_28 ec99905_2639_1_179 ec99905_2639_1_466)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_2639_1_346 ec99905_2639_1_291 ec99905_2639_1_299 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_2639_1_346 ec99905_2639_1_55 ec99905_2639_1_104 ec99905_2639_1_209 ec99905_2639_1_167 (ec99905_2639_1_350 ec99905_2639_1_24 ec99905_2639_1_189 (nat_lit 10) (ec99905_2639_1_342 ec99905_2639_1_40 ec99905_2639_1_24 ec99905_2639_1_241 ec99905_2639_1_343)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_2639_1_346 ec99905_2639_1_49 ec99905_2639_1_130 (nat_lit 7) (ec99905_2639_1_348 (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99905_2639_1_533)) (ec99905_2639_1_106 ec99905_2639_1_378 (ec99905_2639_1_298 ec99905_2639_1_296) ec99905_2639_1_55 ec99905_2639_1_104 (Nat.mul (nat_lit 10) ec99905_2639_1_168) ec99905_2639_1_152 (ec99905_2639_1_409 ec99905_2639_1_24 ec99905_2639_1_168 (nat_lit 10) (ec99905_2639_1_406 ec99905_2639_1_18 ec99905_2639_1_24 ec99905_2639_1_179 ec99905_2639_1_532)) (ec99905_2639_1_408 ec99905_2639_1_49 ec99905_2639_1_139 (nat_lit 7) (ec99905_2639_1_403 (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99905_2639_1_545)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_2639_1_404 ec99905_2639_1_291 ec99905_2639_1_296 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_2639_1_404 ec99905_2639_1_262 ec99905_2639_1_104 ec99905_2639_1_209 ec99905_2639_1_167 (ec99905_2639_1_408 ec99905_2639_1_252 ec99905_2639_1_189 (nat_lit 10) (ec99905_2639_1_403 ec99905_2639_1_40 ec99905_2639_1_252 ec99905_2639_1_244 ec99905_2639_1_407)) (ec99905_2639_1_409 ec99905_2639_1_49 ec99905_2639_1_130 (nat_lit 7) (ec99905_2639_1_406 (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99905_2639_1_545)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335 (Nat.add ec99905_2639_1_177 ec99905_2639_1_118) ec99905_2639_1_262 ec99905_2639_1_104 (Nat.mul (nat_lit 10) ec99905_2639_1_136) (Nat.mul (nat_lit 7) ec99905_2639_1_64) (ec99905_2639_1_369 ec99905_2639_1_252 ec99905_2639_1_136 (nat_lit 10) (ec99905_2639_1_367 ec99905_2639_1_23 ec99905_2639_1_252 ec99905_2639_1_166 ec99905_2639_1_366)) (ec99905_2639_1_371 ec99905_2639_1_49 ec99905_2639_1_64 (nat_lit 7) (ec99905_2639_1_365 (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_2639_1_485)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_2639_1_363 ec99905_2639_1_267 ec99905_2639_1_92 ec99905_2639_1_177 ec99905_2639_1_118 (ec99905_2639_1_371 ec99905_2639_1_252 ec99905_2639_1_123 (nat_lit 100) (ec99905_2639_1_365 ec99905_2639_1_23 ec99905_2639_1_252 ec99905_2639_1_166 ec99905_2639_1_366)) (ec99905_2639_1_369 ec99905_2639_1_49 ec99905_2639_1_78 (nat_lit 70) (ec99905_2639_1_367 (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_2639_1_485)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_2639_1_404 ec99905_2639_1_273 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec99905_2639_1_404 ec99905_2639_1_24 ec99905_2639_1_252 ec99905_2639_1_150 ec99905_2639_1_199 (ec99905_2639_1_403 ec99905_2639_1_18 ec99905_2639_1_24 ec99905_2639_1_179 ec99905_2639_1_532) (ec99905_2639_1_406 ec99905_2639_1_40 ec99905_2639_1_252 ec99905_2639_1_244 ec99905_2639_1_407) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_2639_1_346 ec99905_2639_1_280 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99905_2639_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2639_1_24) ec99905_2639_1_28 ec99905_2639_1_199 ec99905_2639_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec99905_2639_1_346 ec99905_2639_1_24 ec99905_2639_1_199 (ec99905_2639_1_348 ec99905_2639_1_40 ec99905_2639_1_24 ec99905_2639_1_241 ec99905_2639_1_343)) (ec99905_2639_1_348 ec99905_2639_1_18 ec99905_2639_1_28 ec99905_2639_1_179 ec99905_2639_1_466) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2))))))) (ec99905_2639_1_496 e ec99905_2639_1_374 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2639_1_491 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_277 e) ec99905_2639_1_28) (ec99905_2639_1_399 e) ec99905_2639_1_306 ec99905_2639_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_2639_1_491 e) (ec99905_2639_1_277 e) ec99905_2639_1_28 ec99905_2639_1_221 ec99905_2639_1_204 (ec99905_2639_1_488 e ec99905_2639_1_35 (ec99905_2639_1_277 e) ec99905_2639_1_239 (ec99905_2639_1_567 e)) (ec99905_2639_1_488 e ec99905_2639_1_21 ec99905_2639_1_28 ec99905_2639_1_172 (ec99905_2639_1_590 e))) (ec99905_2639_1_492 e ec99905_2639_1_77 (ec99905_2639_1_399 e) (ec99905_2639_1_390 e) (ec99905_2639_1_490 e)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_2639_1_388 e) (ec99905_2639_1_258 e) Bool.false (nat_lit 1) (nat_lit 2) (ec99905_2639_1_441 e) ((by decide +kernel))).1 (ec99905_2639_1_433 e ec_h0)))))

private theorem ec99905_2639_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) ec99905_2639_1_463 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_429 ec99905_2639_1_463) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_429 ec99905_2639_1_463 Bool.false Bool.true (ec99905_2639_1_640 e m)

private theorem ec99905_2639_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_464 ec99905_2639_1_446) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_464 ec99905_2639_1_446 Bool.false Bool.false (ec99905_2639_1_581 e m ec99905_2639_1_462 Bool.false (nat_lit 1638399) (ec99905_2639_1_575 e m (ec99905_2639_1_240 e) (ec99905_2639_1_265 e) ec99905_2639_1_377 ec99905_2639_1_381 (ec99905_2639_1_570 e m ec99905_2639_1_248 (ec99905_2639_1_240 e) (ec99905_2639_1_548 e m) (ec99905_2639_1_601 e m)) (ec99905_2639_1_572 e m ec99905_2639_1_270 (ec99905_2639_1_265 e) (ec99905_2639_1_564 e m) (ec99905_2639_1_571 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_2639_1_230 e) (ec99905_2639_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_2639_1_32 (ec99905_2639_1_8 e))))) (ec99905_2639_1_624 e m)

private theorem ec99905_2639_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) ec99905_2639_1_452 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_473 ec99905_2639_1_452) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_473 ec99905_2639_1_452 Bool.false Bool.false (ec99905_2639_1_642 e ec_h0 m)

private theorem ec99905_2639_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @LE.le Real Real.instLE (ec99905_2639_1_277 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_251 e m) ec99905_2639_1_261) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_334 ec99905_2639_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_576 e m (ec99905_2639_1_277 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_251 e m) ec99905_2639_1_261) ec99905_2639_1_334 ec99905_2639_1_440 (ec99905_2639_1_570 e m ec99905_2639_1_153 (ec99905_2639_1_277 e) (ec99905_2639_1_449 e m) (ec99905_2639_1_611 e m)) (ec99905_2639_1_626 e m)

private theorem ec99905_2639_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2639_1_87 (ec99905_2639_1_402 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e) (Nat.add ec99905_2639_1_319 ec99905_2639_1_448) ec99905_2639_1_87 (ec99905_2639_1_402 e) (Nat.mul (nat_lit 2993) ec99905_2639_1_159) (Nat.mul (nat_lit 10) ec99905_2639_1_227) (ec99905_2639_1_527 e (nat_lit 2993) (ec99905_2639_1_599 e)) (ec99905_2639_1_495 e (ec99905_2639_1_399 e) ec99905_2639_1_227 (nat_lit 10) (ec99905_2639_1_488 e ec99905_2639_1_77 (ec99905_2639_1_399 e) (ec99905_2639_1_390 e) (ec99905_2639_1_490 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2639_1_643 e ec_h0)

private theorem ec99905_2639_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2639_1_142 e)) (ec99905_2639_1_109 e ec99905_2639_1_85) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_368 ec99905_2639_1_416) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_579 e m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2639_1_142 e)) (ec99905_2639_1_109 e ec99905_2639_1_85) ec99905_2639_1_368 ec99905_2639_1_416 (ec99905_2639_1_573 e m (ec99905_2639_1_142 e) ec99905_2639_1_361 (nat_lit 65536) (ec99905_2639_1_570 e m ec99905_2639_1_228 (ec99905_2639_1_142 e) (ec99905_2639_1_539 e m) (ec99905_2639_1_607 e m))) (ec99905_2639_1_632 e m)

private theorem ec99905_2639_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_509 e) (Nat.add ec99905_2639_1_154 ec99905_2639_1_220) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2639_1_524 e ec99905_2639_1_87 (ec99905_2639_1_402 e) ec99905_2639_1_154 ec99905_2639_1_220 (ec99905_2639_1_519 e ec99905_2639_1_49 ec99905_2639_1_124 (nat_lit 2993) (ec99905_2639_1_511 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 787218472)) (ec99905_2639_1_592 e))) (ec99905_2639_1_522 e (ec99905_2639_1_399 e) ec99905_2639_1_192 (nat_lit 10) (ec99905_2639_1_505 e ec99905_2639_1_44 (ec99905_2639_1_399 e) (ec99905_2639_1_430 e) (ec99905_2639_1_513 e))) (ec99905_2639_1_648 e ec_h0)

private theorem ec99905_2639_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_509 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_2639_1_287) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2639_1_520 e ec99905_2639_1_287 Bool.true (nat_lit 65535) (ec99905_2639_1_650 e ec_h0)

private theorem ec99905_2639_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_368 ec99905_2639_1_416) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_649 e m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_2639_1_88 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2639_1_257 (ec99905_2639_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2639_1_232 ec99905_2639_1_257 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327 (Nat.add ec99905_2639_1_186 ec99905_2639_1_237) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2639_1_232 (nat_lit 0) (ec99905_2639_1_57 ec99905_2639_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99905_2639_1_357) (ec99905_2639_1_354 ec99905_2639_1_10 ec99905_2639_1_232 ec99905_2639_1_178 ec99905_2639_1_359) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_2639_1_357 ec99905_2639_1_186 ec99905_2639_1_237 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_2639_1_357 ec99905_2639_1_135 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_2639_1_357 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2639_1_49 (nat_lit 0) ec99905_2639_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99905_2639_1_357) (ec99905_2639_1_355 (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_2639_1_475) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99905_2639_1_357 ec99905_2639_1_98 ec99905_2639_1_232 ec99905_2639_1_121 ec99905_2639_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_2639_1_357 ec99905_2639_1_49 ec99905_2639_1_69 (nat_lit 100) (ec99905_2639_1_354 (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_2639_1_475)) (ec99905_2639_1_355 ec99905_2639_1_10 ec99905_2639_1_232 ec99905_2639_1_178 ec99905_2639_1_359) ec99905_2639_1_316))) ec99905_2639_1_415) (ec99905_2639_1_386 e ec_h0))))

private theorem ec99905_2639_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_509 e) ec99905_2639_1_358 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_509 e) (Nat.add ec99905_2639_1_312 ec99905_2639_1_358) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_509 e) ec99905_2639_1_312 ec99905_2639_1_358 Bool.true Bool.true (ec99905_2639_1_651 e ec_h0)

private theorem ec99905_2639_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.mul (Nat.succ (nat_lit 24)) ec99905_2639_1_465) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_581 e m ec99905_2639_1_465 Bool.true (nat_lit 24) (ec99905_2639_1_652 e ec_h0 m)

private theorem ec99905_2639_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_457 ec99905_2639_1_536) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_457 ec99905_2639_1_536 Bool.false Bool.false (ec99905_2639_1_581 e m ec99905_2639_1_454 Bool.false (nat_lit 3276774) (ec99905_2639_1_574 e m ec99905_2639_1_232 ec99905_2639_1_257 ec99905_2639_1_370 ec99905_2639_1_351 (ec99905_2639_1_570 e m ec99905_2639_1_236 ec99905_2639_1_232 (ec99905_2639_1_544 e m) (ec99905_2639_1_604 e m)) (ec99905_2639_1_572 e m ec99905_2639_1_217 ec99905_2639_1_257 (ec99905_2639_1_531 e m) (ec99905_2639_1_609 e m)) ec99905_2639_1_246)) (ec99905_2639_1_645 e m)

private theorem ec99905_2639_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_318 ec99905_2639_1_428) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_318 ec99905_2639_1_428 Bool.true Bool.true (ec99905_2639_1_581 e m ec99905_2639_1_305 Bool.true (nat_lit 297350459) (ec99905_2639_1_579 e m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2639_1_49 (nat_lit 0) ec99905_2639_1_290 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2639_1_568 e m)) (ec99905_2639_1_619 e m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99905_2639_1_641 e m)

private theorem ec99905_2639_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_509 e) (Nat.add ec99905_2639_1_312 ec99905_2639_1_358) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2639_1_653 e ec_h0 (ec99905_2639_1_520 e ec99905_2639_1_338 Bool.true (nat_lit 9) (ec99905_2639_1_524 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2639_1_399 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_388 e) ec99905_2639_1_85) ec99905_2639_1_218 ec99905_2639_1_259 (ec99905_2639_1_519 e (ec99905_2639_1_399 e) ec99905_2639_1_200 (nat_lit 65536) (ec99905_2639_1_511 e ec99905_2639_1_44 (ec99905_2639_1_399 e) (ec99905_2639_1_430 e) (ec99905_2639_1_513 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2639_1_509 e) (ec99905_2639_1_388 e) ec99905_2639_1_85 ec99905_2639_1_163 ec99905_2639_1_180 (ec99905_2639_1_505 e ec99905_2639_1_7 (ec99905_2639_1_388 e) ec99905_2639_1_160 (ec99905_2639_1_583 e)) (ec99905_2639_1_529 e (nat_lit 1048576) (ec99905_2639_1_597 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_2639_1_388 e)).2.1 (ec99905_2639_1_606 e))))

private theorem ec99905_2639_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2639_1_91 (ec99905_2639_1_395 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e) (Nat.add ec99905_2639_1_312 ec99905_2639_1_358) ec99905_2639_1_91 (ec99905_2639_1_395 e) (Nat.mul (nat_lit 92831744) ec99905_2639_1_125) (Nat.mul (nat_lit 5) ec99905_2639_1_182) (ec99905_2639_1_529 e (nat_lit 92831744) (ec99905_2639_1_597 e)) (ec99905_2639_1_519 e (ec99905_2639_1_388 e) ec99905_2639_1_182 (nat_lit 5) (ec99905_2639_1_511 e ec99905_2639_1_7 (ec99905_2639_1_388 e) ec99905_2639_1_160 (ec99905_2639_1_583 e))) (nat_lit 1) ((by decide +kernel)) (ec99905_2639_1_657 e ec_h0)

private theorem ec99905_2639_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_514 e) (Nat.add ec99905_2639_1_176 ec99905_2639_1_219) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2639_1_514 e) ec99905_2639_1_91 (ec99905_2639_1_395 e) ec99905_2639_1_176 ec99905_2639_1_219 (ec99905_2639_1_518 e ec99905_2639_1_49 ec99905_2639_1_120 (nat_lit 92831744) (ec99905_2639_1_502 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 371327016)) (ec99905_2639_1_594 e))) (ec99905_2639_1_516 e (ec99905_2639_1_388 e) ec99905_2639_1_193 (nat_lit 5) (ec99905_2639_1_512 e ec99905_2639_1_29 (ec99905_2639_1_388 e) (ec99905_2639_1_434 e) (ec99905_2639_1_501 e))) (ec99905_2639_1_658 e ec_h0)

private theorem ec99905_2639_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_514 e) ec99905_2639_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_514 e) (Nat.add ec99905_2639_1_289 ec99905_2639_1_295) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_514 e) ec99905_2639_1_289 ec99905_2639_1_295 Bool.true Bool.false (ec99905_2639_1_659 e ec_h0)

private theorem ec99905_2639_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_514 e) (Nat.add ec99905_2639_1_289 ec99905_2639_1_295) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2639_1_660 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2639_1_514 e) ec99905_2639_1_272 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_2639_1_514 e) (ec99905_2639_1_388 e) (ec99905_2639_1_394 e) ec99905_2639_1_198 ec99905_2639_1_151 (ec99905_2639_1_502 e ec99905_2639_1_29 (ec99905_2639_1_388 e) (ec99905_2639_1_434 e) (ec99905_2639_1_501 e)) (ec99905_2639_1_512 e ec99905_2639_1_16 (ec99905_2639_1_394 e) ec99905_2639_1_165 (ec99905_2639_1_585 e)) (ec99905_2639_1_393 e)))

private theorem ec99905_2639_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_445 ec99905_2639_1_468) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_625 e ec_h0 m (ec99905_2639_1_654 e ec_h0 m)

private theorem ec99905_2639_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2639_1_91 (ec99905_2639_1_400 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e) (Nat.add ec99905_2639_1_289 ec99905_2639_1_295) ec99905_2639_1_91 (ec99905_2639_1_400 e) (Nat.mul (nat_lit 92831744) ec99905_2639_1_138) (Nat.mul (nat_lit 5) ec99905_2639_1_156) (ec99905_2639_1_516 e ec99905_2639_1_49 ec99905_2639_1_138 (nat_lit 92831744) (ec99905_2639_1_512 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 371327016)) (ec99905_2639_1_594 e))) (ec99905_2639_1_518 e (ec99905_2639_1_394 e) ec99905_2639_1_156 (nat_lit 5) (ec99905_2639_1_502 e ec99905_2639_1_16 (ec99905_2639_1_394 e) ec99905_2639_1_165 (ec99905_2639_1_585 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2639_1_661 e ec_h0)

private theorem ec99905_2639_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_510 e) (Nat.add ec99905_2639_1_175 ec99905_2639_1_212) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2639_1_523 e ec99905_2639_1_91 (ec99905_2639_1_400 e) ec99905_2639_1_175 ec99905_2639_1_212 (ec99905_2639_1_521 e ec99905_2639_1_49 ec99905_2639_1_111 (nat_lit 92831744) (ec99905_2639_1_508 e (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335286009876)) (ec99905_2639_1_593 e))) (ec99905_2639_1_517 e (ec99905_2639_1_394 e) ec99905_2639_1_188 (nat_lit 5) (ec99905_2639_1_504 e ec99905_2639_1_41 (ec99905_2639_1_394 e) (ec99905_2639_1_432 e) (ec99905_2639_1_507 e))) (ec99905_2639_1_663 e ec_h0)

private theorem ec99905_2639_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_510 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_2639_1_285) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2639_1_525 e ec99905_2639_1_285 Bool.true (nat_lit 65535) (ec99905_2639_1_664 e ec_h0)

private theorem ec99905_2639_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_510 e) ec99905_2639_1_356 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_510 e) (Nat.add ec99905_2639_1_311 ec99905_2639_1_356) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_510 e) ec99905_2639_1_311 ec99905_2639_1_356 Bool.true Bool.true (ec99905_2639_1_665 e ec_h0)

private theorem ec99905_2639_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_510 e) (Nat.add ec99905_2639_1_311 ec99905_2639_1_356) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2639_1_666 e ec_h0 (ec99905_2639_1_525 e ec99905_2639_1_340 Bool.true (nat_lit 4) (ec99905_2639_1_523 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2639_1_394 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_391 e) ec99905_2639_1_85) ec99905_2639_1_214 ec99905_2639_1_264 (ec99905_2639_1_521 e (ec99905_2639_1_394 e) ec99905_2639_1_205 (nat_lit 65536) (ec99905_2639_1_508 e ec99905_2639_1_41 (ec99905_2639_1_394 e) (ec99905_2639_1_432 e) (ec99905_2639_1_507 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2639_1_510 e) (ec99905_2639_1_391 e) ec99905_2639_1_85 ec99905_2639_1_158 ec99905_2639_1_162 (ec99905_2639_1_504 e ec99905_2639_1_11 (ec99905_2639_1_391 e) ec99905_2639_1_146 (ec99905_2639_1_584 e)) (ec99905_2639_1_530 e (nat_lit 1048576) (ec99905_2639_1_598 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_2639_1_391 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_391 e) (ec99905_2639_1_392 e)))))

private theorem ec99905_2639_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_429 ec99905_2639_1_463) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_644 e m (ec99905_2639_1_656 e m)

private theorem ec99905_2639_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) ec99905_2639_1_551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_534 ec99905_2639_1_551) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_534 ec99905_2639_1_551 Bool.true Bool.false (ec99905_2639_1_668 e m)

private theorem ec99905_2639_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2639_1_105 (ec99905_2639_1_398 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e) (Nat.add ec99905_2639_1_311 ec99905_2639_1_356) ec99905_2639_1_105 (ec99905_2639_1_398 e) (Nat.mul (nat_lit 6083815931904) ec99905_2639_1_140) (Nat.mul (nat_lit 5) ec99905_2639_1_157) (ec99905_2639_1_530 e (nat_lit 6083815931904) (ec99905_2639_1_598 e)) (ec99905_2639_1_521 e (ec99905_2639_1_391 e) ec99905_2639_1_157 (nat_lit 5) (ec99905_2639_1_508 e ec99905_2639_1_11 (ec99905_2639_1_391 e) ec99905_2639_1_146 (ec99905_2639_1_584 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2639_1_667 e ec_h0)

private theorem ec99905_2639_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_481 e m) (Nat.add ec99905_2639_1_171 ec99905_2639_1_203) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_487 e m ec99905_2639_1_105 (ec99905_2639_1_398 e) ec99905_2639_1_171 ec99905_2639_1_203 (ec99905_2639_1_486 e m ec99905_2639_1_49 ec99905_2639_1_133 (nat_lit 6083815931904) (ec99905_2639_1_483 e m (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727656)) (ec99905_2639_1_591 e m))) (ec99905_2639_1_484 e m (ec99905_2639_1_391 e) ec99905_2639_1_155 (nat_lit 5) (ec99905_2639_1_478 e m ec99905_2639_1_3 (ec99905_2639_1_391 e) ec99905_2639_1_183 (ec99905_2639_1_566 e m))) (ec99905_2639_1_670 e ec_h0)

private theorem ec99905_2639_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_481 e m) ec99905_2639_1_297 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_481 e m) (Nat.add ec99905_2639_1_278 ec99905_2639_1_297) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_481 e m) ec99905_2639_1_278 ec99905_2639_1_297 Bool.true Bool.true (ec99905_2639_1_671 e ec_h0 m)

private theorem ec99905_2639_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_444 ec99905_2639_1_538) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_630 e m (ec99905_2639_1_662 e ec_h0 m)

private theorem ec99905_2639_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) ec99905_2639_1_589 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_550 ec99905_2639_1_589) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_550 ec99905_2639_1_589 Bool.true Bool.false (ec99905_2639_1_673 e ec_h0 m)

private theorem ec99905_2639_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_534 ec99905_2639_1_551) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_669 e m (ec99905_2639_1_655 e m)

private theorem ec99905_2639_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) ec99905_2639_1_596 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_588 ec99905_2639_1_596) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_580 e m ec99905_2639_1_588 ec99905_2639_1_596 Bool.true Bool.true (ec99905_2639_1_675 e m)

private theorem ec99905_2639_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_411 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_411 e m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_411 e m) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_414 e m

private theorem ec99905_2639_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m) ec99905_2639_1_14 (ec99905_2639_1_349 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_542 e m

private theorem ec99905_2639_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) ec99905_2639_1_137 (ec99905_2639_1_526 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_602 e m

private theorem ec99905_2639_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727636) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727636) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_38 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_413 e m

private theorem ec99905_2639_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_581 e m

private theorem ec99905_2639_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_61 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_478 e m

private theorem ec99905_2639_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @Eq Real (ec99905_2639_1_332 e m) (ec99905_2639_1_255 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_541 e m

private theorem ec99905_2639_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) ec99905_2639_1_61 (ec99905_2639_1_470 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_480 e m

private theorem ec99905_2639_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m) ec99905_2639_1_34 (ec99905_2639_1_422 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_437 e m

private theorem ec99905_2639_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_61 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_483 e m

private theorem ec99905_2639_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_562 e m

private theorem ec99905_2639_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_438 e m

private theorem ec99905_2639_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_202 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_556 e m

private theorem ec99905_2639_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m) ec99905_2639_1_38 (ec99905_2639_1_396 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_412 e m

private theorem ec99905_2639_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_436 e m

private theorem ec99905_2639_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_554 e m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_554 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_559 e m

private theorem ec99905_2639_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_202 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_557 e m

private theorem ec99905_2639_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) ec99905_2639_1_75 (ec99905_2639_1_474 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_603 e m

private theorem ec99905_2639_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_580 e m

private theorem ec99905_2639_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)) ec99905_2639_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_38 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_547 e m

private theorem ec99905_2639_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_554 e m) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_561 e m

private theorem ec99905_2639_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2639_1_336 e m) (ec99905_2639_1_391 e)) → @LT.lt Real Real.instLT (ec99905_2639_1_391 e) (ec99905_2639_1_709 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2639_1_336 e m) (ec99905_2639_1_391 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_2639_1_709 e m) (ec99905_2639_1_391 e) h

private theorem ec99905_2639_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2639_1_336 e m) (ec99905_2639_1_391 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_391 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_709 e m)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2639_1_336 e m) (ec99905_2639_1_391 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_2639_1_391 e) (ec99905_2639_1_709 e m) (ec99905_2639_1_710 e m h) (ec99905_2639_1_392 e)

private theorem ec99905_2639_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (m : Nat), @LE.le Nat instLENat m (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2639_1_336 e m) (ec99905_2639_1_391 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (m : Nat) (hm : @LE.le Nat instLENat m (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2639_1_336 e m) (ec99905_2639_1_391 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (Nat.add ec99905_2639_1_588 ec99905_2639_1_596) (ec99905_2639_1_676 e m (ec99905_2639_1_674 e ec_h0 m (ec99905_2639_1_705 e m ec99905_2639_1_540 ec99905_2639_1_546 Bool.false Bool.false (ec99905_2639_1_646 e ec_h0 m (ec99905_2639_1_682 e m ec99905_2639_1_450 Bool.false (nat_lit 1638399) (ec99905_2639_1_576 e m (ec99905_2639_1_53 m) (ec99905_2639_1_240 e) ec99905_2639_1_329 ec99905_2639_1_376 (ec99905_2639_1_570 e m ec99905_2639_1_131 (ec99905_2639_1_53 m) (ec99905_2639_1_424 e) (ec99905_2639_1_612 e m)) (ec99905_2639_1_572 e m ec99905_2639_1_248 (ec99905_2639_1_240 e) (ec99905_2639_1_548 e m) (ec99905_2639_1_601 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_2639_1_26 m) (ec99905_2639_1_230 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe m (ec99905_2639_1_216 e) hm) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_2639_1_26 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2639_1_26 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_2639_1_709 e m) ec99905_2639_1_49 (ec99905_2639_1_292 e m).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m) (Nat.add ec99905_2639_1_249 ec99905_2639_1_187) ec99905_2639_1_49 (ec99905_2639_1_709 e m) ec99905_2639_1_63 (ec99905_2639_1_58 ec99905_2639_1_2) (ec99905_2639_1_707 e m) (ec99905_2639_1_681 e m ec99905_2639_1_2 (ec99905_2639_1_709 e m) ec99905_2639_1_184 (ec99905_2639_1_693 e m)) (nat_lit 4) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_695 e m) ec99905_2639_1_249 ec99905_2639_1_187 Bool.true Bool.true (ec99905_2639_1_677 e m ec99905_2639_1_105 (ec99905_2639_1_704 e m) ec99905_2639_1_127 ec99905_2639_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_695 e m) ec99905_2639_1_49 ec99905_2639_1_67 (nat_lit 6083815931904) (ec99905_2639_1_681 e m (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727636)) (ec99905_2639_1_535 e m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_695 e m) (ec99905_2639_1_709 e m) ec99905_2639_1_122 (nat_lit 5) (ec99905_2639_1_410 e m ec99905_2639_1_2 (ec99905_2639_1_709 e m) ec99905_2639_1_184 (ec99905_2639_1_693 e m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m) (Nat.add ec99905_2639_1_278 ec99905_2639_1_297) ec99905_2639_1_105 (ec99905_2639_1_704 e m) (Nat.mul (nat_lit 6083815931904) ec99905_2639_1_129) (Nat.mul (nat_lit 5) ec99905_2639_1_191) (ec99905_2639_1_484 e m ec99905_2639_1_49 ec99905_2639_1_129 (nat_lit 6083815931904) (ec99905_2639_1_683 e m (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727656)) (ec99905_2639_1_591 e m))) (ec99905_2639_1_486 e m (ec99905_2639_1_709 e m) ec99905_2639_1_191 (nat_lit 5) (ec99905_2639_1_688 e m ec99905_2639_1_33 (ec99905_2639_1_709 e m) (ec99905_2639_1_431 e) (ec99905_2639_1_686 e m))) (nat_lit 0) ((by decide +kernel)) (ec99905_2639_1_672 e ec_h0 m (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2639_1_481 e m) ec99905_2639_1_275 Bool.true (nat_lit 4) (ec99905_2639_1_487 e m (ec99905_2639_1_391 e) (ec99905_2639_1_709 e m) ec99905_2639_1_173 ec99905_2639_1_206 (ec99905_2639_1_688 e m ec99905_2639_1_3 (ec99905_2639_1_391 e) ec99905_2639_1_183 (ec99905_2639_1_566 e m)) (ec99905_2639_1_683 e m ec99905_2639_1_33 (ec99905_2639_1_709 e m) (ec99905_2639_1_431 e) (ec99905_2639_1_686 e m)) (ec99905_2639_1_710 e m h)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_2639_1_695 e m) ec99905_2639_1_107 Bool.true (nat_lit 6083815931898) (ec99905_2639_1_677 e m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2639_1_49 (nat_lit 0) ec99905_2639_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2639_1_695 e m)) (ec99905_2639_1_707 e m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))) (ec99905_2639_1_705 e m ec99905_2639_1_482 ec99905_2639_1_471 Bool.false Bool.false (ec99905_2639_1_682 e m ec99905_2639_1_476 Bool.false (nat_lit 1638399) (ec99905_2639_1_633 e m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_2639_1_26 m) (ec99905_2639_1_88 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec99905_2639_1_34 (ec99905_2639_1_422 e m) ec99905_2639_1_309 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_678 e m) (nat_lit 0) ec99905_2639_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_2639_1_692 e m)) (ec99905_2639_1_697 e m ec99905_2639_1_14 (ec99905_2639_1_678 e m) (ec99905_2639_1_706 e m) (ec99905_2639_1_687 e m)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2639_1_692 e m) ec99905_2639_1_134 ec99905_2639_1_233 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2639_1_692 e m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_696 e m) (nat_lit 0) ec99905_2639_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2639_1_692 e m)) (ec99905_2639_1_690 e m (nat_lit 1) (ec99905_2639_1_696 e m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2639_1_679 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_701 e m) (ec99905_2639_1_696 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_394 e) (ec99905_2639_1_701 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2639_1_388 e) (ec99905_2639_1_394 e) (ec99905_2639_1_606 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_2639_1_394 e) (ec99905_2639_1_388 e) (ec99905_2639_1_393 e))) (ec99905_2639_1_711 e m h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_2639_1_701 e m) (ec99905_2639_1_696 e m) (ec99905_2639_1_294 e m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2639_1_692 e m) (ec99905_2639_1_696 e m) (ec99905_2639_1_703 e m) ec99905_2639_1_73 ec99905_2639_1_181 (ec99905_2639_1_697 e m (nat_lit 1) (ec99905_2639_1_696 e m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2639_1_679 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_692 e m) (ec99905_2639_1_678 e m) ec99905_2639_1_114 (nat_lit 2) (ec99905_2639_1_690 e m ec99905_2639_1_14 (ec99905_2639_1_678 e m) (ec99905_2639_1_706 e m) (ec99905_2639_1_687 e m))) (ec99905_2639_1_685 e m))))))) (ec99905_2639_1_682 e m ec99905_2639_1_467 Bool.false (nat_lit 1638399) (ec99905_2639_1_647 e m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 2) (ec99905_2639_1_258 e) (ec99905_2639_1_678 e m) (ec99905_2639_1_433 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m) (Nat.add ec99905_2639_1_456 ec99905_2639_1_500) (ec99905_2639_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_2639_1_678 e m)) (ec99905_2639_1_207 ec99905_2639_1_31) (Nat.mul (nat_lit 4) ec99905_2639_1_254) (ec99905_2639_1_691 e m ec99905_2639_1_31 (ec99905_2639_1_258 e) (ec99905_2639_1_684 e m) (ec99905_2639_1_702 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_694 e m) (ec99905_2639_1_678 e m) ec99905_2639_1_254 (nat_lit 4) (ec99905_2639_1_699 e m ec99905_2639_1_75 (ec99905_2639_1_678 e m) (ec99905_2639_1_700 e m) (ec99905_2639_1_680 e m))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_2639_1_620 e m (ec99905_2639_1_689 e m ec99905_2639_1_375 ec99905_2639_1_455 Bool.false Bool.true (ec99905_2639_1_560 e m (ec99905_2639_1_258 e) (ec99905_2639_1_397 e) ec99905_2639_1_234 ec99905_2639_1_293 (ec99905_2639_1_699 e m ec99905_2639_1_31 (ec99905_2639_1_258 e) (ec99905_2639_1_684 e m) (ec99905_2639_1_702 e m)) (ec99905_2639_1_698 e m (ec99905_2639_1_388 e) ec99905_2639_1_274 (nat_lit 2) (ec99905_2639_1_691 e m ec99905_2639_1_169 (ec99905_2639_1_388 e) (ec99905_2639_1_543 e m) (ec99905_2639_1_555 e m))) (ec99905_2639_1_528 e)) (ec99905_2639_1_689 e m ec99905_2639_1_364 ec99905_2639_1_360 Bool.false Bool.true (ec99905_2639_1_708 e m ec99905_2639_1_352 Bool.false (nat_lit 1) (ec99905_2639_1_563 e m (ec99905_2639_1_696 e m) (ec99905_2639_1_703 e m) ec99905_2639_1_224 ec99905_2639_1_268 (ec99905_2639_1_699 e m ec99905_2639_1_22 (ec99905_2639_1_696 e m) (ec99905_2639_1_372 e m) (ec99905_2639_1_605 e m)) (ec99905_2639_1_698 e m (ec99905_2639_1_678 e m) ec99905_2639_1_250 (nat_lit 2) (ec99905_2639_1_691 e m ec99905_2639_1_75 (ec99905_2639_1_678 e m) (ec99905_2639_1_700 e m) (ec99905_2639_1_680 e m))) (ec99905_2639_1_685 e m))) (ec99905_2639_1_708 e m ec99905_2639_1_337 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2639_1_694 e m) (ec99905_2639_1_394 e) (ec99905_2639_1_701 e m) ec99905_2639_1_266 ec99905_2639_1_211 (ec99905_2639_1_699 e m ec99905_2639_1_137 (ec99905_2639_1_394 e) (ec99905_2639_1_526 e m) (ec99905_2639_1_600 e m)) (ec99905_2639_1_691 e m (nat_lit 1) (ec99905_2639_1_701 e m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec99905_2639_1_608 e m)) (ec99905_2639_1_711 e m h)))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma format_aux (m : ℕ) (hm : m ≤ 3 * e.s) :
    ((e.deg + 1 : ℝ)^m) ≤ exp ((e.s:ℝ)^3 / 2) * (e.k:ℝ)^m := by
  calc
    _ ≤ ((e.s:ℝ)^2 * e.k)^m := by
      gcongr
      exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2545_1_138 e) (ec99905_2545_1_120 e)) (ec99905_2545_1_444 e ec_h0)))
    _ ≤ _ := by
      rw [mul_pow]; gcongr
      exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_2639_1_336 e m) (ec99905_2639_1_391 e)) (ec99905_2639_1_712 e ec_h0 m hm)))

private theorem ec99905_3645_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec99905_3645_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_3645_1_9 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_3645_1_9 e)).1

private theorem ec99905_3645_1_38 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_3645_1_46 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_3645_1_61 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec99905_3645_1_46 (nat_lit 1)

private theorem ec99905_3645_1_66 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_3645_1_42

private theorem ec99905_3645_1_69 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s ec99905_3645_1_42 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_3645_1_42

private theorem ec99905_3645_1_78 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_3645_1_42

private theorem ec99905_3645_1_79 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_3645_1_42

private theorem ec99905_3645_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s ec99905_3645_1_80 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_123 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec99905_3645_1_107 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec99905_3645_1_107 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec99905_3645_1_107

private theorem ec99905_3645_1_125 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_3645_1_104 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_3645_1_104 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_3645_1_104

private theorem ec99905_3645_1_129 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s ec99905_3645_1_71 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_131 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s ec99905_3645_1_88 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec99905_3645_1_88

private theorem ec99905_3645_1_142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_143 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_145 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_148 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec99905_3645_1_88

private theorem ec99905_3645_1_154 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_156 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec99905_3645_1_88

private theorem ec99905_3645_1_157 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_3645_1_80 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_160 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_161 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7215545319428) ec99905_3645_1_71 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_163 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec99905_3645_1_88

private theorem ec99905_3645_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_3645_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_62 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LE.le Real Real.instLE (ec99905_3645_1_62 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_3645_1_62 e) ec99905_3645_1_45 ((by decide +kernel))

private theorem ec99905_3645_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_3645_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_62 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LE.le Real Real.instLE (ec99905_3645_1_62 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_247 e).2

private theorem ec99905_3645_1_275 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_3645_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec99905_3645_1_55)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_3645_1_111 ec99905_3645_1_55 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.int (nat_lit 1))

private theorem ec99905_3645_1_276 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_3645_1_263)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_3645_1_263)) ec99905_3645_1_263) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_3645_1_263

private theorem ec99905_3645_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_3645_1_102 (ec99905_3645_1_62 e)) (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_3645_1_102 (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5))

private theorem ec99905_3645_1_278 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_3645_1_263)) ec99905_3645_1_263 :=
  ec99905_3645_1_276.2

private theorem ec99905_3645_1_279 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_3645_1_263) :=
  ec99905_3645_1_276.1

private theorem ec99905_3645_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_3645_1_290 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_3645_1_290 e))) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_3645_1_290 e)

private theorem ec99905_3645_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_293 e).1

private theorem ec99905_3645_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_3645_1_290 e))) (ec99905_3645_1_290 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_293 e).2

private theorem ec99905_3645_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec99905_3645_1_297 e) (@Int.cast Real Real.instIntCast (@Int.ceil Real Real.instRing Real.linearOrder Real.instFloorRing (ec99905_3645_1_297 e)))) (@LT.lt Real Real.instLT (@Int.cast Real Real.instIntCast (@Int.ceil Real Real.instRing Real.linearOrder Real.instFloorRing (ec99905_3645_1_297 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_297 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_ceil (ec99905_3645_1_297 e)

private theorem ec99905_3645_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_3645_1_297 e) (@Int.cast Real Real.instIntCast (@Int.ceil Real Real.instRing Real.linearOrder Real.instFloorRing (ec99905_3645_1_297 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_305 e).1

private theorem ec99905_3645_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Int.cast Real Real.instIntCast (@Neg.neg Int Int.instNegInt (ec99905_3645_1_352 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (@Int.cast Real Real.instIntCast (ec99905_3645_1_352 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_neg (ec99905_3645_1_352 e)

private theorem ec99905_3645_1_384 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_3645_1_263) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_3645_1_55)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_3645_1_263 ec99905_3645_1_55 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec99905_3645_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Int.cast Real Real.instIntCast (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (ec99905_3645_1_352 e) ec99905_3645_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Int.cast Real Real.instIntCast (ec99905_3645_1_352 e)) (@Int.cast Real Real.instIntCast ec99905_3645_1_40)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_add (ec99905_3645_1_352 e) ec99905_3645_1_40

private theorem ec99905_3645_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419

private theorem ec99905_3645_1_453 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 ec99905_3645_1_43 ec99905_3645_1_419 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419

private theorem ec99905_3645_1_454 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419

private theorem ec99905_3645_1_455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) ec99905_3645_1_37 (ec99905_3645_1_428 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)

private theorem ec99905_3645_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_37 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)

private theorem ec99905_3645_1_458 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_3645_1_451

private theorem ec99905_3645_1_463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_37 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)

private theorem ec99905_3645_1_465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_451 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_3645_1_451

private theorem ec99905_3645_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_90 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

private theorem ec99905_3645_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

private theorem ec99905_3645_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_460 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_460 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_460 e)

private theorem ec99905_3645_1_474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) ec99905_3645_1_90 (ec99905_3645_1_417 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

private theorem ec99905_3645_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_90 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

private theorem ec99905_3645_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_470 e)

private theorem ec99905_3645_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_3645_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) (ec99905_3645_1_62 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_3645_1_290 e) (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 0) (ec99905_3645_1_277 e)

private theorem ec99905_3645_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_62 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_274 (ec99905_3645_1_62 e) ec99905_3645_1_279 (ec99905_3645_1_20 e ec_h0)

private theorem ec99905_3645_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_274) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_62 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_3645_1_274 (ec99905_3645_1_62 e) (ec99905_3645_1_20 e ec_h0) ec99905_3645_1_279

private theorem ec99905_3645_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_3645_1_490 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_3645_1_490 e))) (ec99905_3645_1_490 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_3645_1_490 e)

private theorem ec99905_3645_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_3645_1_490 e))) (ec99905_3645_1_490 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_495 e).2

private theorem ec99905_3645_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

private theorem ec99905_3645_1_513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

private theorem ec99905_3645_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) ec99905_3645_1_72 (ec99905_3645_1_487 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

private theorem ec99905_3645_1_517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

private theorem ec99905_3645_1_518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_515 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_515 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_515 e)

private theorem ec99905_3645_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_470 e) ec99905_3645_1_55 ec99905_3645_1_126 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_3645_1_55) (Nat.mul n ec99905_3645_1_126) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_3645_1_470 e) ec99905_3645_1_55 ec99905_3645_1_126

private theorem ec99905_3645_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Int.cast Real Real.instIntCast (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (ec99905_3645_1_432 e) (ec99905_3645_1_374 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Int.cast Real Real.instIntCast (ec99905_3645_1_432 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (@Int.cast Real Real.instIntCast (ec99905_3645_1_374 e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_sub (ec99905_3645_1_432 e) (ec99905_3645_1_374 e)

private theorem ec99905_3645_1_541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) ec99905_3645_1_68 (ec99905_3645_1_519 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)

private theorem ec99905_3645_1_542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)

private theorem ec99905_3645_1_544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_68 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)

private theorem ec99905_3645_1_545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_68 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)

private theorem ec99905_3645_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_543 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_543 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_543 e)

private theorem ec99905_3645_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_543 e)

private theorem ec99905_3645_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_145 (ec99905_3645_1_538 e)

private theorem ec99905_3645_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_160 (ec99905_3645_1_538 e)

private theorem ec99905_3645_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_143 (ec99905_3645_1_538 e)

private theorem ec99905_3645_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) ec99905_3645_1_71 (ec99905_3645_1_538 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_129 (ec99905_3645_1_538 e)

private theorem ec99905_3645_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_564 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_564 e)

private theorem ec99905_3645_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_564 e)

private theorem ec99905_3645_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) ec99905_3645_1_52 (ec99905_3645_1_552 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)

private theorem ec99905_3645_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_52 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)

private theorem ec99905_3645_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_52 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)

private theorem ec99905_3645_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_578 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_578 e)

private theorem ec99905_3645_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) ec99905_3645_1_88 (ec99905_3645_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_131 (ec99905_3645_1_557 e)

private theorem ec99905_3645_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_88 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_163 (ec99905_3645_1_557 e)

private theorem ec99905_3645_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_156 (ec99905_3645_1_557 e)

private theorem ec99905_3645_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_148 (ec99905_3645_1_557 e)

private theorem ec99905_3645_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec99905_3645_1_569 e) (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58)) (And (@LE.le Real Real.instLE ec99905_3645_1_58 (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58)) (And (@LE.le Real Real.instLE (ec99905_3645_1_569 e) ec99905_3645_1_58 → @Eq Real (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58) ec99905_3645_1_58) (@LE.le Real Real.instLE ec99905_3645_1_58 (ec99905_3645_1_569 e) → @Eq Real (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58) (ec99905_3645_1_569 e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec99905_3645_1_569 e) ec99905_3645_1_58

private theorem ec99905_3645_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_575 e) (ec99905_3645_1_32 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_3645_1_32 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_575 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_3645_1_575 e) (ec99905_3645_1_32 e)).2.2.1

private theorem ec99905_3645_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_42 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_78 (ec99905_3645_1_592 e)

private theorem ec99905_3645_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_42 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_66 (ec99905_3645_1_592 e)

private theorem ec99905_3645_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) ec99905_3645_1_42 (ec99905_3645_1_592 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_69 (ec99905_3645_1_592 e)

private theorem ec99905_3645_1_607 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

private theorem ec99905_3645_1_608 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

private theorem ec99905_3645_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_160 (ec99905_3645_1_593 e)

private theorem ec99905_3645_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_145 (ec99905_3645_1_593 e)

private theorem ec99905_3645_1_612 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

private theorem ec99905_3645_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) ec99905_3645_1_55 ec99905_3645_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_3645_1_55) (Nat.mul n ec99905_3645_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_3645_1_564 e) ec99905_3645_1_55 ec99905_3645_1_150

private theorem ec99905_3645_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) ec99905_3645_1_71 (ec99905_3645_1_593 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_129 (ec99905_3645_1_593 e)

private theorem ec99905_3645_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 ec99905_3645_1_147 ec99905_3645_1_583 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

private theorem ec99905_3645_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_143 (ec99905_3645_1_593 e)

private theorem ec99905_3645_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_112 e) → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_3645_1_112 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_580 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_3645_1_112 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_112 e) → @LE.le Real Real.instLE (ec99905_3645_1_112 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_580 e) → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_580 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_580 e))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)).2.2.2.2.2

private theorem ec99905_3645_1_619 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_3645_1_610

private theorem ec99905_3645_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_605 e)

private theorem ec99905_3645_1_621 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_3645_1_610

private theorem ec99905_3645_1_622 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_3645_1_610

private theorem ec99905_3645_1_623 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_3645_1_610

private theorem ec99905_3645_1_624 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_3645_1_610

private theorem ec99905_3645_1_625 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec99905_3645_1_610

private theorem ec99905_3645_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_605 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_605 e)

private theorem ec99905_3645_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_375 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_297 e) (ec99905_3645_1_375 e) (ec99905_3645_1_298 e) (ec99905_3645_1_325 e)

private theorem ec99905_3645_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_154 (ec99905_3645_1_632 e)

private theorem ec99905_3645_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_122 (ec99905_3645_1_632 e)

private theorem ec99905_3645_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_156 (ec99905_3645_1_631 e)

private theorem ec99905_3645_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_142 (ec99905_3645_1_632 e)

private theorem ec99905_3645_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_148 (ec99905_3645_1_631 e)

private theorem ec99905_3645_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_88 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_163 (ec99905_3645_1_631 e)

private theorem ec99905_3645_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) ec99905_3645_1_88 (ec99905_3645_1_631 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_131 (ec99905_3645_1_631 e)

private theorem ec99905_3645_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) ec99905_3645_1_80 (ec99905_3645_1_632 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_119 (ec99905_3645_1_632 e)

private theorem ec99905_3645_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_654 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_654 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_654 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_654 e)

private theorem ec99905_3645_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_654 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_654 e)

private theorem ec99905_3645_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_628 e) ec99905_3645_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_3645_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_628 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_3645_1_628 e) ec99905_3645_1_35 ((by decide +kernel))).2.2.1

private theorem ec99905_3645_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) ec99905_3645_1_55 ec99905_3645_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_3645_1_55) (Nat.mul n ec99905_3645_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_3645_1_605 e) ec99905_3645_1_55 ec99905_3645_1_150

private theorem ec99905_3645_1_676 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 ec99905_3645_1_22 ec99905_3645_1_175 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 ec99905_3645_1_22 ec99905_3645_1_282 ec99905_3645_1_175 ec99905_3645_1_453

private theorem ec99905_3645_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) ec99905_3645_1_25 ec99905_3645_1_196 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) ec99905_3645_1_25 (ec99905_3645_1_297 e) ec99905_3645_1_196 (ec99905_3645_1_455 e)

private theorem ec99905_3645_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) ec99905_3645_1_47 (ec99905_3645_1_327 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_471 e ec99905_3645_1_47 (ec99905_3645_1_62 e) (ec99905_3645_1_327 e) (ec99905_3645_1_474 e)

private theorem ec99905_3645_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_3645_1_494 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec99905_3645_1_317 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_3645_1_494 e) (ec99905_3645_1_317 e) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_3645_1_317 e) ec99905_3645_1_292 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec99905_3645_1_270 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))

private theorem ec99905_3645_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) ec99905_3645_1_53 (ec99905_3645_1_420 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_512 e ec99905_3645_1_53 (ec99905_3645_1_62 e) (ec99905_3645_1_420 e) (ec99905_3645_1_516 e)

private theorem ec99905_3645_1_694 :
    @LE.le Real Real.instLE ec99905_3645_1_104 ec99905_3645_1_296 :=
  ec99905_3645_1_125 ec99905_3645_1_263 ec99905_3645_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_3645_1_263 ec99905_3645_1_104 ec99905_3645_1_384) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_3645_1_296 ec99905_3645_1_263 ec99905_3645_1_278)

private theorem ec99905_3645_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_142 (ec99905_3645_1_693 e)

private theorem ec99905_3645_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_122 (ec99905_3645_1_693 e)

private theorem ec99905_3645_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) ec99905_3645_1_80 (ec99905_3645_1_693 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_119 (ec99905_3645_1_693 e)

private theorem ec99905_3645_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_37 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_463 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862980)) (ec99905_3645_1_677 e)

private theorem ec99905_3645_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_154 (ec99905_3645_1_693 e)

private theorem ec99905_3645_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_700 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_700 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_700 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_700 e)

private theorem ec99905_3645_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_700 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_3645_1_700 e)

private theorem ec99905_3645_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) ec99905_3645_1_26 ec99905_3645_1_184 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_471 e ec99905_3645_1_26 (ec99905_3645_1_103 e) ec99905_3645_1_184 (ec99905_3645_1_678 e)

private theorem ec99905_3645_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) ec99905_3645_1_36 (ec99905_3645_1_467 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_542 e ec99905_3645_1_36 ec99905_3645_1_111 (ec99905_3645_1_467 e) (ec99905_3645_1_541 e)

private theorem ec99905_3645_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) ec99905_3645_1_50 (ec99905_3645_1_426 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_566 e ec99905_3645_1_50 (ec99905_3645_1_330 e) (ec99905_3645_1_426 e) (ec99905_3645_1_568 e)

private theorem ec99905_3645_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) ec99905_3645_1_7 (ec99905_3645_1_425 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) ec99905_3645_1_7 (ec99905_3645_1_375 e) (ec99905_3645_1_425 e) (ec99905_3645_1_574 e)

private theorem ec99905_3645_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_42 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_66 (ec99905_3645_1_715 e)

private theorem ec99905_3645_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) ec99905_3645_1_42 (ec99905_3645_1_715 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_69 (ec99905_3645_1_715 e)

private theorem ec99905_3645_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_42 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_78 (ec99905_3645_1_715 e)

private theorem ec99905_3645_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e)) (ec99905_3645_1_297 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 ec99905_3645_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_590 e ec99905_3645_1_33 (ec99905_3645_1_297 e) (ec99905_3645_1_468 e) (ec99905_3645_1_586 e)

private theorem ec99905_3645_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) ec99905_3645_1_33 (ec99905_3645_1_468 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_591 e ec99905_3645_1_33 (ec99905_3645_1_297 e) (ec99905_3645_1_468 e) (ec99905_3645_1_586 e)

private theorem ec99905_3645_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_90 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_466 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26476548)) (ec99905_3645_1_706 e)

private theorem ec99905_3645_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) ec99905_3645_1_14 ec99905_3645_1_207 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_512 e ec99905_3645_1_14 (ec99905_3645_1_290 e) ec99905_3645_1_207 (ec99905_3645_1_691 e)

private theorem ec99905_3645_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) ec99905_3645_1_16 (ec99905_3645_1_509 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_79 (ec99905_3645_1_592 e) ec99905_3645_1_16 (ec99905_3645_1_317 e) (ec99905_3645_1_509 e) (ec99905_3645_1_604 e)

private theorem ec99905_3645_1_730 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 ec99905_3645_1_73 ec99905_3645_1_496 :=
  ec99905_3645_1_608 ec99905_3645_1_73 ec99905_3645_1_296 ec99905_3645_1_496 ec99905_3645_1_616

private theorem ec99905_3645_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) ec99905_3645_1_50 (ec99905_3645_1_473 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_609 e ec99905_3645_1_50 (ec99905_3645_1_388 e) (ec99905_3645_1_473 e) (ec99905_3645_1_614 e)

private theorem ec99905_3645_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_628 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_627 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_3645_1_628 e) (ec99905_3645_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_3645_1_562 e) (ec99905_3645_1_32 e))

private theorem ec99905_3645_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) ec99905_3645_1_33 (ec99905_3645_1_479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_649 e ec99905_3645_1_33 (ec99905_3645_1_445 e) (ec99905_3645_1_479 e) (ec99905_3645_1_652 e)

private theorem ec99905_3645_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) ec99905_3645_1_42 (ec99905_3645_1_482 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_645 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_482 e) (ec99905_3645_1_653 e)

private theorem ec99905_3645_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) ec99905_3645_1_13 ec99905_3645_1_199 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_542 e ec99905_3645_1_13 (ec99905_3645_1_375 e) ec99905_3645_1_199 (ec99905_3645_1_707 e)

private theorem ec99905_3645_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_669 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_667 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_3645_1_669 e) (ec99905_3645_1_667 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_3645_1_606 e) ec99905_3645_1_35)

private theorem ec99905_3645_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) ec99905_3645_1_6 ec99905_3645_1_191 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_566 e ec99905_3645_1_6 (ec99905_3645_1_297 e) ec99905_3645_1_191 (ec99905_3645_1_713 e)

private theorem ec99905_3645_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)

private theorem ec99905_3645_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)

private theorem ec99905_3645_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_238 (ec99905_3645_1_743 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)

private theorem ec99905_3645_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)

private theorem ec99905_3645_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_748 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_748 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_3645_1_748 e)

private theorem ec99905_3645_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) ec99905_3645_1_10 ec99905_3645_1_183 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_591 e ec99905_3645_1_10 (ec99905_3645_1_375 e) ec99905_3645_1_183 (ec99905_3645_1_723 e)

private theorem ec99905_3645_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_748 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_748 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_3645_1_748 e)

private theorem ec99905_3645_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_748 e)

private theorem ec99905_3645_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_68 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_544 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862984)) (ec99905_3645_1_737 e)

private theorem ec99905_3645_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) ec99905_3645_1_6 ec99905_3645_1_191 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_609 e ec99905_3645_1_6 (ec99905_3645_1_375 e) ec99905_3645_1_191 (ec99905_3645_1_731 e)

private theorem ec99905_3645_1_759 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 ec99905_3645_1_31 ec99905_3645_1_326 :=
  ec99905_3645_1_608 ec99905_3645_1_31 ec99905_3645_1_282 ec99905_3645_1_326 ec99905_3645_1_730

private theorem ec99905_3645_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_565 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428)) (ec99905_3645_1_741 e)

private theorem ec99905_3645_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) ec99905_3645_1_16 (ec99905_3645_1_405 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_645 e ec99905_3645_1_16 ec99905_3645_1_111 (ec99905_3645_1_405 e) (ec99905_3645_1_736 e)

private theorem ec99905_3645_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) ec99905_3645_1_10 (ec99905_3645_1_406 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_649 e ec99905_3645_1_10 ec99905_3645_1_111 (ec99905_3645_1_406 e) (ec99905_3645_1_735 e)

private theorem ec99905_3645_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_321 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_283 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)

private theorem ec99905_3645_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_283 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)

private theorem ec99905_3645_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_321 (ec99905_3645_1_766 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_283 (ec99905_3645_1_767 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)

private theorem ec99905_3645_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)

private theorem ec99905_3645_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_611 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428)) (ec99905_3645_1_758 e)

private theorem ec99905_3645_1_796 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 ec99905_3645_1_1 ec99905_3645_1_192 :=
  ec99905_3645_1_608 ec99905_3645_1_1 ec99905_3645_1_99 ec99905_3645_1_192 ec99905_3645_1_759

private theorem ec99905_3645_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) ec99905_3645_1_42 (ec99905_3645_1_675 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_702 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_675 e) (ec99905_3645_1_699 e)

private theorem ec99905_3645_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) ec99905_3645_1_282 ec99905_3645_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_3645_1_282) (Nat.mul n ec99905_3645_1_391) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_790 e ec99905_3645_1_282 ec99905_3645_1_391

private theorem ec99905_3645_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e)) (ec99905_3645_1_375 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_647 e (nat_lit 1) (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_3645_1_765 e)

private theorem ec99905_3645_1_803 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_147 (nat_lit 1)) :=
  ec99905_3645_1_607 (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec99905_3645_1_796

private theorem ec99905_3645_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) ec99905_3645_1_16 (ec99905_3645_1_674 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_79 (ec99905_3645_1_715 e) ec99905_3645_1_16 (ec99905_3645_1_635 e) (ec99905_3645_1_674 e) (ec99905_3645_1_720 e)

private theorem ec99905_3645_1_807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_251 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)

private theorem ec99905_3645_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_251 (ec99905_3645_1_806 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)

private theorem ec99905_3645_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_251 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)

private theorem ec99905_3645_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)

private theorem ec99905_3645_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) ec99905_3645_1_16 (ec99905_3645_1_430 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_702 e ec99905_3645_1_16 (ec99905_3645_1_569 e) (ec99905_3645_1_430 e) (ec99905_3645_1_797 e)

private theorem ec99905_3645_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_224 (ec99905_3645_1_734 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_224 (ec99905_3645_1_445 e) (ec99905_3645_1_734 e) (ec99905_3645_1_750 e)

private theorem ec99905_3645_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)) (ec99905_3645_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_238 ec99905_3645_1_224) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_749 e ec99905_3645_1_224 (ec99905_3645_1_445 e) (ec99905_3645_1_734 e) (ec99905_3645_1_750 e)

private theorem ec99905_3645_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_285 (ec99905_3645_1_746 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_285 (ec99905_3645_1_585 e) (ec99905_3645_1_746 e) (ec99905_3645_1_773 e)

private theorem ec99905_3645_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_273 (ec99905_3645_1_761 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_273 (ec99905_3645_1_388 e) (ec99905_3645_1_761 e) (ec99905_3645_1_776 e)

private theorem ec99905_3645_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_181 (ec99905_3645_1_709 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_181 (ec99905_3645_1_569 e) (ec99905_3645_1_709 e) (ec99905_3645_1_818 e)

private theorem ec99905_3645_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_236 (ec99905_3645_1_805 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_236 (ec99905_3645_1_317 e) (ec99905_3645_1_805 e) (ec99905_3645_1_808 e)

private theorem ec99905_3645_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_265 (ec99905_3645_1_738 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_265 (ec99905_3645_1_170 e) (ec99905_3645_1_738 e) (ec99905_3645_1_820 e)

private theorem ec99905_3645_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_135 (ec99905_3645_1_643 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_135 (ec99905_3645_1_596 e) (ec99905_3645_1_643 e) (ec99905_3645_1_822 e)

private theorem ec99905_3645_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_254 (ec99905_3645_1_744 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_254 (ec99905_3645_1_450 e) (ec99905_3645_1_744 e) (ec99905_3645_1_821 e)

private theorem ec99905_3645_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_82 (ec99905_3645_1_594 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_82 ec99905_3645_1_111 (ec99905_3645_1_594 e) (ec99905_3645_1_825 e)

private theorem ec99905_3645_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_255 (ec99905_3645_1_733 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_255 ec99905_3645_1_263 (ec99905_3645_1_733 e) (ec99905_3645_1_824 e)

private theorem ec99905_3645_1_829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_239 (ec99905_3645_1_725 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_239 (ec99905_3645_1_599 e) (ec99905_3645_1_725 e) (ec99905_3645_1_826 e)

private theorem ec99905_3645_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_34 (ec99905_3645_1_483 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_34 (ec99905_3645_1_375 e) (ec99905_3645_1_483 e) (ec99905_3645_1_827 e)

private theorem ec99905_3645_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_2 (ec99905_3645_1_429 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_2 ec99905_3645_1_55 (ec99905_3645_1_429 e) (ec99905_3645_1_830 e)

private theorem ec99905_3645_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_233 (ec99905_3645_1_802 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_233 (ec99905_3645_1_494 e) (ec99905_3645_1_802 e) (ec99905_3645_1_823 e)

private theorem ec99905_3645_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_240 (ec99905_3645_1_696 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_240 (ec99905_3645_1_637 e) (ec99905_3645_1_696 e) (ec99905_3645_1_828 e)

private theorem ec99905_3645_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_219 (ec99905_3645_1_687 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_219 (ec99905_3645_1_580 e) (ec99905_3645_1_687 e) (ec99905_3645_1_829 e)

private theorem ec99905_3645_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_445 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_157 (ec99905_3645_1_632 e) (Nat.add ec99905_3645_1_194 ec99905_3645_1_485) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_445 e) (nat_lit 0) ec99905_3645_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_3645_1_654 e)) (ec99905_3645_1_648 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_482 e) (ec99905_3645_1_653 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_3645_1_655 e ec99905_3645_1_194 ec99905_3645_1_485 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_654 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_375 e) (nat_lit 0) ec99905_3645_1_139 (ec99905_3645_1_658 e) (ec99905_3645_1_646 e (nat_lit 1) (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_764 e)) (ec99905_3645_1_638 e)) (ec99905_3645_1_655 e ec99905_3645_1_234 ec99905_3645_1_407 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_3645_1_654 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_111 (nat_lit 0) ec99905_3645_1_200 (ec99905_3645_1_658 e) (ec99905_3645_1_646 e ec99905_3645_1_16 ec99905_3645_1_111 (ec99905_3645_1_405 e) (ec99905_3645_1_736 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 ec99905_3645_1_111 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_3645_1_111 ec99905_3645_1_55 ec99905_3645_1_275)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_3645_1_654 e) (ec99905_3645_1_434 e) (ec99905_3645_1_445 e) ec99905_3645_1_287 ec99905_3645_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_3645_1_654 e) (ec99905_3645_1_375 e) ec99905_3645_1_111 ec99905_3645_1_159 ec99905_3645_1_173 (ec99905_3645_1_648 e (nat_lit 1) (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_764 e)) (ec99905_3645_1_648 e ec99905_3645_1_16 ec99905_3645_1_111 (ec99905_3645_1_405 e) (ec99905_3645_1_736 e))) (ec99905_3645_1_646 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_482 e) (ec99905_3645_1_653 e)) (ec99905_3645_1_392 e))))

private theorem ec99905_3645_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_230 (ec99905_3645_1_683 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_230 ec99905_3645_1_296 (ec99905_3645_1_683 e) (ec99905_3645_1_833 e)

private theorem ec99905_3645_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_174 (ec99905_3645_1_679 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_174 (ec99905_3645_1_62 e) (ec99905_3645_1_679 e) (ec99905_3645_1_834 e)

private theorem ec99905_3645_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_3645_1_107 (ec99905_3645_1_330 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_123 (ec99905_3645_1_290 e) (ec99905_3645_1_330 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) (Nat.add ec99905_3645_1_358 ec99905_3645_1_355) ec99905_3645_1_107 (ec99905_3645_1_290 e) (Nat.mul (nat_lit 27525120) ec99905_3645_1_133) (ec99905_3645_1_105 ec99905_3645_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_3645_1_515 e) ec99905_3645_1_55 ec99905_3645_1_133 (nat_lit 27525120) (ec99905_3645_1_513 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 110100504)) (ec99905_3645_1_727 e))) (ec99905_3645_1_517 e ec99905_3645_1_14 (ec99905_3645_1_290 e) ec99905_3645_1_207 (ec99905_3645_1_691 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_515 e) ec99905_3645_1_358 ec99905_3645_1_355 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_3645_1_515 e) ec99905_3645_1_338 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_515 e) ec99905_3645_1_101 (ec99905_3645_1_62 e) ec99905_3645_1_198 ec99905_3645_1_226 (ec99905_3645_1_518 e ec99905_3645_1_55 ec99905_3645_1_136 (nat_lit 5505024) (ec99905_3645_1_517 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 110100504)) (ec99905_3645_1_727 e))) (ec99905_3645_1_513 e ec99905_3645_1_53 (ec99905_3645_1_62 e) (ec99905_3645_1_420 e) (ec99905_3645_1_516 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) (Nat.add ec99905_3645_1_345 ec99905_3645_1_431) ec99905_3645_1_101 (ec99905_3645_1_62 e) (Nat.mul (nat_lit 5505024) ec99905_3645_1_126) (ec99905_3645_1_98 ec99905_3645_1_47) (ec99905_3645_1_523 e (nat_lit 5505024) (ec99905_3645_1_726 e)) (ec99905_3645_1_475 e ec99905_3645_1_47 (ec99905_3645_1_62 e) (ec99905_3645_1_327 e) (ec99905_3645_1_474 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_470 e) ec99905_3645_1_345 ec99905_3645_1_431 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_3645_1_470 e) ec99905_3645_1_320 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_3645_1_470 e) ec99905_3645_1_104 (ec99905_3645_1_103 e) ec99905_3645_1_197 ec99905_3645_1_209 (ec99905_3645_1_476 e ec99905_3645_1_55 ec99905_3645_1_164 (nat_lit 100) (ec99905_3645_1_475 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26476548)) (ec99905_3645_1_706 e))) (ec99905_3645_1_466 e ec99905_3645_1_26 (ec99905_3645_1_103 e) ec99905_3645_1_184 (ec99905_3645_1_678 e)) (ec99905_3645_1_125 ec99905_3645_1_296 (ec99905_3645_1_103 e) ec99905_3645_1_694 (ec99905_3645_1_493 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_3645_1_103 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_62 e) ec99905_3645_1_118) ec99905_3645_1_228 ec99905_3645_1_342 (ec99905_3645_1_476 e (ec99905_3645_1_103 e) ec99905_3645_1_205 (nat_lit 65536) (ec99905_3645_1_475 e ec99905_3645_1_26 (ec99905_3645_1_103 e) ec99905_3645_1_184 (ec99905_3645_1_678 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_3645_1_470 e) (ec99905_3645_1_62 e) ec99905_3645_1_118 ec99905_3645_1_215 ec99905_3645_1_187 (ec99905_3645_1_466 e ec99905_3645_1_47 (ec99905_3645_1_62 e) (ec99905_3645_1_327 e) (ec99905_3645_1_474 e)) (ec99905_3645_1_523 e (nat_lit 1048576) (ec99905_3645_1_726 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_3645_1_62 e)).2.1 (ec99905_3645_1_29 e))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_3645_1_515 e) (ec99905_3645_1_100 e) (ec99905_3645_1_290 e) ec99905_3645_1_243 ec99905_3645_1_204 (ec99905_3645_1_518 e (ec99905_3645_1_62 e) ec99905_3645_1_231 (nat_lit 5) (ec99905_3645_1_517 e ec99905_3645_1_53 (ec99905_3645_1_62 e) (ec99905_3645_1_420 e) (ec99905_3645_1_516 e))) (ec99905_3645_1_513 e ec99905_3645_1_14 (ec99905_3645_1_290 e) ec99905_3645_1_207 (ec99905_3645_1_691 e)) (ec99905_3645_1_491 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_3645_1_330 e) (ec99905_3645_1_290 e) (ec99905_3645_1_299 e))

private theorem ec99905_3645_1_839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_177 (ec99905_3645_1_799 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_177 (ec99905_3645_1_503 e) (ec99905_3645_1_799 e) (ec99905_3645_1_832 e)

private theorem ec99905_3645_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_208 (ec99905_3645_1_670 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_208 (ec99905_3645_1_103 e) (ec99905_3645_1_670 e) (ec99905_3645_1_836 e)

private theorem ec99905_3645_1_841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) (ec99905_3645_1_103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 ec99905_3645_1_208) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_775 e ec99905_3645_1_208 (ec99905_3645_1_103 e) (ec99905_3645_1_670 e) (ec99905_3645_1_836 e)

private theorem ec99905_3645_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (ec99905_3645_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_283 ec99905_3645_1_141) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_771 e ec99905_3645_1_141 (ec99905_3645_1_290 e) (ec99905_3645_1_630 e) (ec99905_3645_1_837 e)

private theorem ec99905_3645_1_843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_141 (ec99905_3645_1_630 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_141 (ec99905_3645_1_290 e) (ec99905_3645_1_630 e) (ec99905_3645_1_837 e)

private theorem ec99905_3645_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_77 (ec99905_3645_1_533 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_77 ec99905_3645_1_274 (ec99905_3645_1_533 e) (ec99905_3645_1_843 e)

private theorem ec99905_3645_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_120 (ec99905_3645_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_120 ec99905_3645_1_282 (ec99905_3645_1_589 e) (ec99905_3645_1_840 e)

private theorem ec99905_3645_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) ec99905_3645_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 ec99905_3645_1_120) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_775 e ec99905_3645_1_120 ec99905_3645_1_282 (ec99905_3645_1_589 e) (ec99905_3645_1_840 e)

private theorem ec99905_3645_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_41 ec99905_3645_1_422 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_41 (ec99905_3645_1_330 e) ec99905_3645_1_422 (ec99905_3645_1_844 e)

private theorem ec99905_3645_1_848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_87 (ec99905_3645_1_486 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_87 (ec99905_3645_1_344 e) (ec99905_3645_1_486 e) (ec99905_3645_1_845 e)

private theorem ec99905_3645_1_849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_149 (ec99905_3645_1_763 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_149 (ec99905_3645_1_629 e) (ec99905_3645_1_763 e) (ec99905_3645_1_839 e)

private theorem ec99905_3645_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_0 ec99905_3645_1_206 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_0 ec99905_3645_1_282 ec99905_3645_1_206 (ec99905_3645_1_847 e)

private theorem ec99905_3645_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_39 (ec99905_3645_1_440 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e) (ec99905_3645_1_848 e)

private theorem ec99905_3645_1_852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_283 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_771 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9407839477591871325285600)) (ec99905_3645_1_850 e)

private theorem ec99905_3645_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_3645_1_282) (Nat.mul (nat_lit 1) ec99905_3645_1_335) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_789 e ec99905_3645_1_282 ec99905_3645_1_335 (nat_lit 1) (ec99905_3645_1_771 e ec99905_3645_1_0 ec99905_3645_1_282 ec99905_3645_1_206 (ec99905_3645_1_847 e))

private theorem ec99905_3645_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 ec99905_3645_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_775 e ec99905_3645_1_24 ec99905_3645_1_55 (ec99905_3645_1_361 e) (ec99905_3645_1_851 e)

private theorem ec99905_3645_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_24 (ec99905_3645_1_361 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_24 ec99905_3645_1_55 (ec99905_3645_1_361 e) (ec99905_3645_1_851 e)

private theorem ec99905_3645_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_76 (ec99905_3645_1_740 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_76 (ec99905_3645_1_671 e) (ec99905_3645_1_740 e) (ec99905_3645_1_849 e)

private theorem ec99905_3645_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_44 (ec99905_3645_1_714 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_44 (ec99905_3645_1_636 e) (ec99905_3645_1_714 e) (ec99905_3645_1_856 e)

private theorem ec99905_3645_1_858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_23 (ec99905_3645_1_673 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_23 (ec99905_3645_1_635 e) (ec99905_3645_1_673 e) (ec99905_3645_1_857 e)

private theorem ec99905_3645_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_3645_1_55 (ec99905_3645_1_297 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) (Nat.add ec99905_3645_1_266 ec99905_3645_1_212) ec99905_3645_1_55 (ec99905_3645_1_297 e) ec99905_3645_1_74 (ec99905_3645_1_60 ec99905_3645_1_25) (ec99905_3645_1_701 e) (ec99905_3645_1_457 e ec99905_3645_1_25 (ec99905_3645_1_297 e) ec99905_3645_1_196 (ec99905_3645_1_455 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_460 e) ec99905_3645_1_266 ec99905_3645_1_212 Bool.true Bool.true (ec99905_3645_1_472 e ec99905_3645_1_113 (ec99905_3645_1_297 e) ec99905_3645_1_166 ec99905_3645_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_460 e) ec99905_3645_1_55 ec99905_3645_1_89 (nat_lit 1803885215744) (ec99905_3645_1_457 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862980)) (ec99905_3645_1_677 e))) (ec99905_3645_1_463 e ec99905_3645_1_25 (ec99905_3645_1_297 e) ec99905_3645_1_196 (ec99905_3645_1_455 e)) (ec99905_3645_1_161 (ec99905_3645_1_538 e) ec99905_3645_1_535 ec99905_3645_1_113 (ec99905_3645_1_297 e) ec99905_3645_1_203 ec99905_3645_1_171 (ec99905_3645_1_613 e (nat_lit 1803885215744) (ec99905_3645_1_762 e)) (ec99905_3645_1_567 e ec99905_3645_1_6 (ec99905_3645_1_297 e) ec99905_3645_1_191 (ec99905_3645_1_713 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_564 e) ec99905_3645_1_360 ec99905_3645_1_433 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_3645_1_564 e) ec99905_3645_1_334 Bool.true (nat_lit 65535) (ec99905_3645_1_570 e ec99905_3645_1_107 (ec99905_3645_1_330 e) ec99905_3645_1_193 ec99905_3645_1_223 (ec99905_3645_1_573 e ec99905_3645_1_55 ec99905_3645_1_155 (nat_lit 27525120) (ec99905_3645_1_567 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428)) (ec99905_3645_1_741 e))) (ec99905_3645_1_565 e ec99905_3645_1_50 (ec99905_3645_1_330 e) (ec99905_3645_1_426 e) (ec99905_3645_1_568 e)) (ec99905_3645_1_838 e ec_h0))) (ec99905_3645_1_570 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_3645_1_330 e)) (ec99905_3645_1_304 e ec99905_3645_1_118) ec99905_3645_1_237 ec99905_3645_1_323 (ec99905_3645_1_573 e (ec99905_3645_1_330 e) ec99905_3645_1_218 (nat_lit 65536) (ec99905_3645_1_567 e ec99905_3645_1_50 (ec99905_3645_1_330 e) (ec99905_3645_1_426 e) (ec99905_3645_1_568 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_3645_1_564 e) (ec99905_3645_1_297 e) ec99905_3645_1_118 ec99905_3645_1_179 ec99905_3645_1_172 (ec99905_3645_1_565 e ec99905_3645_1_6 (ec99905_3645_1_297 e) ec99905_3645_1_191 (ec99905_3645_1_713 e)) (ec99905_3645_1_613 e (nat_lit 1048576) (ec99905_3645_1_762 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_3645_1_297 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_297 e) (ec99905_3645_1_298 e))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_3645_1_460 e) ec99905_3645_1_121 Bool.true (nat_lit 1803885215742) (ec99905_3645_1_472 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_460 e)) (ec99905_3645_1_701 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec99905_3645_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_3645_1_296 (ec99905_3645_1_103 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_424 ec99905_3645_1_404) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_794 e ec99905_3645_1_296 (ec99905_3645_1_103 e) ec99905_3645_1_424 ec99905_3645_1_404 (ec99905_3645_1_769 e ec99905_3645_1_230 ec99905_3645_1_296 (ec99905_3645_1_683 e) (ec99905_3645_1_833 e)) (ec99905_3645_1_841 e)

private theorem ec99905_3645_1_861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_450 e) ec99905_3645_1_314) (Nat.add ec99905_3645_1_437 ec99905_3645_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_793 e (ec99905_3645_1_450 e) ec99905_3645_1_314 ec99905_3645_1_437 ec99905_3645_1_350 (ec99905_3645_1_771 e ec99905_3645_1_254 (ec99905_3645_1_450 e) (ec99905_3645_1_744 e) (ec99905_3645_1_821 e)) (ec99905_3645_1_853 e)

private theorem ec99905_3645_1_862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_424 ec99905_3645_1_404) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_860 e (ec99905_3645_1_493 e ec_h0)

private theorem ec99905_3645_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (ec99905_3645_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_251 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_807 e (nat_lit 1) (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec99905_3645_1_858 e)

private theorem ec99905_3645_1_864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_3645_1_672 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_251 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_810 e (nat_lit 1) (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec99905_3645_1_858 e)

private theorem ec99905_3645_1_865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_635 e)) (Nat.mul (nat_lit 2) ec99905_3645_1_288) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_812 e (ec99905_3645_1_635 e) ec99905_3645_1_288 (nat_lit 2) (ec99905_3645_1_807 e ec99905_3645_1_23 (ec99905_3645_1_635 e) (ec99905_3645_1_673 e) (ec99905_3645_1_857 e))

private theorem ec99905_3645_1_866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_3645_1_521) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_521 Bool.false (nat_lit 1) (ec99905_3645_1_815 e (ec99905_3645_1_494 e) (ec99905_3645_1_503 e) ec99905_3645_1_380 ec99905_3645_1_371 (ec99905_3645_1_810 e ec99905_3645_1_233 (ec99905_3645_1_494 e) (ec99905_3645_1_802 e) (ec99905_3645_1_823 e)) (ec99905_3645_1_807 e ec99905_3645_1_177 (ec99905_3645_1_503 e) (ec99905_3645_1_799 e) (ec99905_3645_1_832 e)) (ec99905_3645_1_498 e))

private theorem ec99905_3645_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (ec99905_3645_1_636 e) ec99905_3645_1_311 → @Eq Real (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_284 ec99905_3645_1_311) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_814 e (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) ec99905_3645_1_284 ec99905_3645_1_311 (ec99905_3645_1_810 e ec99905_3645_1_23 (ec99905_3645_1_635 e) (ec99905_3645_1_673 e) (ec99905_3645_1_857 e))

private theorem ec99905_3645_1_868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add ec99905_3645_1_180 ec99905_3645_1_189) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_548 e ec99905_3645_1_113 (ec99905_3645_1_375 e) ec99905_3645_1_180 ec99905_3645_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_543 e) ec99905_3645_1_55 ec99905_3645_1_138 (nat_lit 1803885215744) (ec99905_3645_1_545 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862984)) (ec99905_3645_1_737 e))) (ec99905_3645_1_544 e ec99905_3645_1_13 (ec99905_3645_1_375 e) ec99905_3645_1_199 (ec99905_3645_1_707 e)) (ec99905_3645_1_161 (ec99905_3645_1_593 e) ec99905_3645_1_535 ec99905_3645_1_113 (ec99905_3645_1_375 e) ec99905_3645_1_203 ec99905_3645_1_171 (ec99905_3645_1_662 e (nat_lit 1803885215744) (ec99905_3645_1_795 e)) (ec99905_3645_1_617 e ec99905_3645_1_6 (ec99905_3645_1_375 e) ec99905_3645_1_191 (ec99905_3645_1_731 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_605 e) ec99905_3645_1_360 ec99905_3645_1_433 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_3645_1_605 e) ec99905_3645_1_334 Bool.true (nat_lit 65535) (ec99905_3645_1_626 e ec99905_3645_1_107 (ec99905_3645_1_388 e) ec99905_3645_1_193 ec99905_3645_1_223 (ec99905_3645_1_620 e ec99905_3645_1_55 ec99905_3645_1_155 (nat_lit 27525120) (ec99905_3645_1_617 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428)) (ec99905_3645_1_758 e))) (ec99905_3645_1_611 e ec99905_3645_1_50 (ec99905_3645_1_388 e) (ec99905_3645_1_473 e) (ec99905_3645_1_614 e)) (ec99905_3645_1_123 (ec99905_3645_1_330 e) (ec99905_3645_1_388 e) (ec99905_3645_1_838 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_3645_1_297 e) (ec99905_3645_1_375 e) (ec99905_3645_1_325 e) (ec99905_3645_1_298 e))))) (ec99905_3645_1_626 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_3645_1_388 e)) (ec99905_3645_1_378 e ec99905_3645_1_118) ec99905_3645_1_237 ec99905_3645_1_323 (ec99905_3645_1_620 e (ec99905_3645_1_388 e) ec99905_3645_1_218 (nat_lit 65536) (ec99905_3645_1_617 e ec99905_3645_1_50 (ec99905_3645_1_388 e) (ec99905_3645_1_473 e) (ec99905_3645_1_614 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_3645_1_605 e) (ec99905_3645_1_375 e) ec99905_3645_1_118 ec99905_3645_1_179 ec99905_3645_1_172 (ec99905_3645_1_611 e ec99905_3645_1_6 (ec99905_3645_1_375 e) ec99905_3645_1_191 (ec99905_3645_1_731 e)) (ec99905_3645_1_662 e (nat_lit 1048576) (ec99905_3645_1_795 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_3645_1_375 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_375 e) (ec99905_3645_1_638 e))))))

private theorem ec99905_3645_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) ec99905_3645_1_235 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add ec99905_3645_1_318 ec99905_3645_1_235) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_549 e ec99905_3645_1_318 ec99905_3645_1_235 Bool.true Bool.true (ec99905_3645_1_868 e ec_h0)

private theorem ec99905_3645_1_870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_290 e) (ec99905_3645_1_100 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_402 ec99905_3645_1_387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_3645_1_774 e) (ec99905_3645_1_100 e) (ec99905_3645_1_290 e) ec99905_3645_1_402 ec99905_3645_1_387 (ec99905_3645_1_787 e (ec99905_3645_1_62 e) ec99905_3645_1_396 (nat_lit 5) (ec99905_3645_1_770 e ec99905_3645_1_174 (ec99905_3645_1_62 e) (ec99905_3645_1_679 e) (ec99905_3645_1_834 e))) (ec99905_3645_1_842 e)

private theorem ec99905_3645_1_871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 84) ec99905_3645_1_251 (Nat.add (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec99905_3645_1_356) (ec99905_3645_1_262 ec99905_3645_1_236))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) Bool.true → @LT.lt Real Real.instLT (ec99905_3645_1_317 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_3645_1_629 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) (ec99905_3645_1_317 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_3645_1_629 e)) (ec99905_3645_1_262 ec99905_3645_1_236) (Nat.mul (nat_lit 4) ec99905_3645_1_356) (ec99905_3645_1_807 e ec99905_3645_1_236 (ec99905_3645_1_317 e) (ec99905_3645_1_805 e) (ec99905_3645_1_808 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_809 e) (ec99905_3645_1_629 e) ec99905_3645_1_356 (nat_lit 4) (ec99905_3645_1_810 e ec99905_3645_1_149 (ec99905_3645_1_629 e) (ec99905_3645_1_763 e) (ec99905_3645_1_839 e)))

private theorem ec99905_3645_1_872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 84) ec99905_3645_1_251 (Nat.add (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) ec99905_3645_1_356) (ec99905_3645_1_262 ec99905_3645_1_236))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) Bool.true → @LT.lt Real Real.instLT (ec99905_3645_1_317 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_3645_1_629 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_871 e (nat_lit 0)

private theorem ec99905_3645_1_873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) Bool.true → @LT.lt Real Real.instLT (ec99905_3645_1_317 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_3645_1_629 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_872 e ((by decide +kernel))

private theorem ec99905_3645_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_637 e) ec99905_3645_1_324) (Nat.add ec99905_3645_1_438 ec99905_3645_1_408) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_788 e (ec99905_3645_1_637 e) ec99905_3645_1_324 ec99905_3645_1_438 ec99905_3645_1_408 (ec99905_3645_1_775 e ec99905_3645_1_240 (ec99905_3645_1_637 e) (ec99905_3645_1_696 e) (ec99905_3645_1_828 e)) (ec99905_3645_1_798 e (nat_lit 2) (ec99905_3645_1_846 e))

private theorem ec99905_3645_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_3645_1_274 (ec99905_3645_1_62 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_363 ec99905_3645_1_397) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_786 e ec99905_3645_1_274 (ec99905_3645_1_62 e) ec99905_3645_1_363 ec99905_3645_1_397 (ec99905_3645_1_770 e ec99905_3645_1_77 ec99905_3645_1_274 (ec99905_3645_1_533 e) (ec99905_3645_1_843 e)) (ec99905_3645_1_771 e ec99905_3645_1_174 (ec99905_3645_1_62 e) (ec99905_3645_1_679 e) (ec99905_3645_1_834 e))

private theorem ec99905_3645_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_363 ec99905_3645_1_397) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_875 e (ec99905_3645_1_20 e ec_h0)

private theorem ec99905_3645_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_402 ec99905_3645_1_387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_870 e (ec99905_3645_1_491 e)

private theorem ec99905_3645_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 5119)) ec99905_3645_1_551) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_780 e ec99905_3645_1_551 Bool.false (nat_lit 5119) (ec99905_3645_1_862 e ec_h0)

private theorem ec99905_3645_1_879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_588 e) (Nat.add ec99905_3645_1_130 ec99905_3645_1_222) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_3645_1_588 e) ec99905_3645_1_55 (ec99905_3645_1_297 e) ec99905_3645_1_130 ec99905_3645_1_222 (ec99905_3645_1_587 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_3645_1_753 e)) (ec99905_3645_1_722 e) (ec99905_3645_1_859 e ec_h0)

private theorem ec99905_3645_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (Nat.add (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec99905_3645_1_376) (ec99905_3645_1_294 ec99905_3645_1_219))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) s → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) (ec99905_3645_1_294 ec99905_3645_1_219) (Nat.mul (nat_lit 256) ec99905_3645_1_376) (ec99905_3645_1_771 e ec99905_3645_1_219 (ec99905_3645_1_580 e) (ec99905_3645_1_687 e) (ec99905_3645_1_829 e)) (ec99905_3645_1_787 e (ec99905_3645_1_290 e) ec99905_3645_1_376 (nat_lit 256) (ec99905_3645_1_770 e ec99905_3645_1_141 (ec99905_3645_1_290 e) (ec99905_3645_1_630 e) (ec99905_3645_1_837 e)))

private theorem ec99905_3645_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (Nat.add (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (Nat.mul (nat_lit 256) ec99905_3645_1_376) (ec99905_3645_1_294 ec99905_3645_1_219))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) s → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_880 e (nat_lit 99)

private theorem ec99905_3645_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) s → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_881 e ((by decide +kernel))

private theorem ec99905_3645_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) Bool.true → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_882 e Bool.true

private theorem ec99905_3645_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add ec99905_3645_1_318 ec99905_3645_1_235) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_869 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_3645_1_543 e) ec99905_3645_1_190 Bool.true (nat_lit 1803885215742) (ec99905_3645_1_548 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_543 e)) (ec99905_3645_1_756 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec99905_3645_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) ec99905_3645_1_480 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_525 ec99905_3645_1_480) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_813 e ec99905_3645_1_525 ec99905_3645_1_480 Bool.false Bool.false (ec99905_3645_1_866 e)

private theorem ec99905_3645_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 127499)) ec99905_3645_1_524) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_781 e ec99905_3645_1_524 Bool.false (nat_lit 127499) (ec99905_3645_1_876 e ec_h0)

private theorem ec99905_3645_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 25499)) ec99905_3645_1_532) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_532 Bool.false (nat_lit 25499) (ec99905_3645_1_877 e)

private theorem ec99905_3645_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (ec99905_3645_1_640 e) ec99905_3645_1_307 → @Eq Real (ec99905_3645_1_672 e) (ec99905_3645_1_640 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_271 ec99905_3645_1_307) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_814 e (ec99905_3645_1_672 e) (ec99905_3645_1_640 e) ec99905_3645_1_271 ec99905_3645_1_307 (ec99905_3645_1_864 e)

private theorem ec99905_3645_1_889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_615 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_559 ec99905_3645_1_615) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_782 e ec99905_3645_1_559 ec99905_3645_1_615 Bool.false Bool.false (ec99905_3645_1_878 e ec_h0)

private theorem ec99905_3645_1_890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_3645_1_263 ec99905_3645_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_367 ec99905_3645_1_444) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_785 e ec99905_3645_1_104 ec99905_3645_1_263 ec99905_3645_1_367 ec99905_3645_1_444 (ec99905_3645_1_779 e ec99905_3645_1_55 ec99905_3645_1_347 (nat_lit 100) (ec99905_3645_1_769 e ec99905_3645_1_24 ec99905_3645_1_55 (ec99905_3645_1_361 e) (ec99905_3645_1_851 e))) (ec99905_3645_1_775 e ec99905_3645_1_255 ec99905_3645_1_263 (ec99905_3645_1_733 e) (ec99905_3645_1_824 e))

private theorem ec99905_3645_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_367 ec99905_3645_1_444) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_890 e ec99905_3645_1_384

private theorem ec99905_3645_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_330 e) (ec99905_3645_1_290 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_348 ec99905_3645_1_387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_792 e (ec99905_3645_1_330 e) (ec99905_3645_1_290 e) ec99905_3645_1_348 ec99905_3645_1_387 (ec99905_3645_1_770 e ec99905_3645_1_41 (ec99905_3645_1_330 e) ec99905_3645_1_422 (ec99905_3645_1_844 e)) (ec99905_3645_1_842 e)

private theorem ec99905_3645_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_561 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_528 ec99905_3645_1_561) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_528 ec99905_3645_1_561 Bool.false Bool.false (ec99905_3645_1_886 e ec_h0)

private theorem ec99905_3645_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_348 ec99905_3645_1_387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_892 e (ec99905_3645_1_299 e)

private theorem ec99905_3645_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 5119)) ec99905_3645_1_547) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_780 e ec99905_3645_1_547 Bool.false (nat_lit 5119) (ec99905_3645_1_891 e)

private theorem ec99905_3645_1_896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add ec99905_3645_1_308 ec99905_3645_1_427) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_549 e ec99905_3645_1_308 ec99905_3645_1_427 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_3645_1_543 e) ec99905_3645_1_111 ec99905_3645_1_55 ec99905_3645_1_214 ec99905_3645_1_140 (ec99905_3645_1_545 e ec99905_3645_1_36 ec99905_3645_1_111 (ec99905_3645_1_467 e) (ec99905_3645_1_541 e)) (ec99905_3645_1_756 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_3645_1_111 ec99905_3645_1_55 ec99905_3645_1_275)) (ec99905_3645_1_884 e ec_h0)

private theorem ec99905_3645_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_3645_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_388 e) ec99905_3645_1_314) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_436 ec99905_3645_1_537) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_786 e (ec99905_3645_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_388 e) ec99905_3645_1_314) ec99905_3645_1_436 ec99905_3645_1_537 (ec99905_3645_1_770 e ec99905_3645_1_254 (ec99905_3645_1_450 e) (ec99905_3645_1_744 e) (ec99905_3645_1_821 e)) (ec99905_3645_1_793 e (ec99905_3645_1_388 e) ec99905_3645_1_314 ec99905_3645_1_443 ec99905_3645_1_350 (ec99905_3645_1_771 e ec99905_3645_1_273 (ec99905_3645_1_388 e) (ec99905_3645_1_761 e) (ec99905_3645_1_776 e)) (ec99905_3645_1_853 e))

private theorem ec99905_3645_1_898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_588 e) (Nat.add ec99905_3645_1_412 ec99905_3645_1_313) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_588 e) ec99905_3645_1_412 ec99905_3645_1_313 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_588 e) (ec99905_3645_1_375 e) (ec99905_3645_1_304 e ec99905_3645_1_55) ec99905_3645_1_195 ec99905_3645_1_312 (ec99905_3645_1_587 e ec99905_3645_1_10 (ec99905_3645_1_375 e) ec99905_3645_1_183 (ec99905_3645_1_723 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_3645_1_588 e) (ec99905_3645_1_297 e) ec99905_3645_1_55 ec99905_3645_1_222 ec99905_3645_1_152 (ec99905_3645_1_722 e) (ec99905_3645_1_590 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_3645_1_753 e))) (ec99905_3645_1_305 e).2) (ec99905_3645_1_879 e ec_h0)

private theorem ec99905_3645_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_103 e) ec99905_3645_1_28) (Nat.add ec99905_3645_1_404 ec99905_3645_1_369) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_788 e (ec99905_3645_1_103 e) ec99905_3645_1_28 ec99905_3645_1_404 ec99905_3645_1_369 (ec99905_3645_1_841 e) (ec99905_3645_1_775 e ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e) (ec99905_3645_1_848 e))

private theorem ec99905_3645_1_900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_3645_1_103 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_416 ec99905_3645_1_381) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_785 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_3645_1_103 e)) (ec99905_3645_1_344 e) ec99905_3645_1_416 ec99905_3645_1_381 (ec99905_3645_1_779 e (ec99905_3645_1_103 e) ec99905_3645_1_414 (nat_lit 3) (ec99905_3645_1_769 e ec99905_3645_1_208 (ec99905_3645_1_103 e) (ec99905_3645_1_670 e) (ec99905_3645_1_836 e))) (ec99905_3645_1_775 e ec99905_3645_1_87 (ec99905_3645_1_344 e) (ec99905_3645_1_486 e) (ec99905_3645_1_845 e))

private theorem ec99905_3645_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_3645_1_514) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_514 Bool.false (nat_lit 99) (ec99905_3645_1_894 e)

private theorem ec99905_3645_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_416 ec99905_3645_1_381) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_900 e (ec99905_3645_1_250 e).2.1

private theorem ec99905_3645_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_700 e) (Nat.add ec99905_3645_1_241 ec99905_3645_1_478) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_703 e ec99905_3645_1_241 ec99905_3645_1_478 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_700 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_445 e) (nat_lit 0) ec99905_3645_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_700 e)) (ec99905_3645_1_698 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_675 e) (ec99905_3645_1_699 e)) (ec99905_3645_1_835 e)) (ec99905_3645_1_703 e ec99905_3645_1_202 ec99905_3645_1_403 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_3645_1_700 e) (ec99905_3645_1_393 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_159 (nat_lit 0) (ec99905_3645_1_697 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_817 e)) (ec99905_3645_1_704 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec99905_3645_1_393 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) (Nat.add ec99905_3645_1_201 ec99905_3645_1_253) (ec99905_3645_1_393 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_63 (nat_lit 1)) (nat_lit 0) (ec99905_3645_1_577 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec99905_3645_1_717 e)) (ec99905_3645_1_579 e) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_578 e) ec99905_3645_1_201 ec99905_3645_1_253 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_578 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_375 e) (nat_lit 0) ec99905_3645_1_151 (ec99905_3645_1_579 e) (ec99905_3645_1_577 e ec99905_3645_1_7 (ec99905_3645_1_375 e) (ec99905_3645_1_425 e) (ec99905_3645_1_574 e)) (ec99905_3645_1_638 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_3645_1_578 e) (ec99905_3645_1_393 e) (ec99905_3645_1_379 e) ec99905_3645_1_75 ec99905_3645_1_158 (ec99905_3645_1_576 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec99905_3645_1_717 e)) (ec99905_3645_1_576 e ec99905_3645_1_7 (ec99905_3645_1_375 e) (ec99905_3645_1_425 e) (ec99905_3645_1_574 e)) (ec99905_3645_1_359 e)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_3645_1_700 e) (ec99905_3645_1_563 e) (ec99905_3645_1_569 e) ec99905_3645_1_301 ec99905_3645_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_3645_1_700 e) (ec99905_3645_1_445 e) (ec99905_3645_1_399 e) ec99905_3645_1_220 ec99905_3645_1_139 (ec99905_3645_1_697 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_675 e) (ec99905_3645_1_699 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_3645_1_700 e) (ec99905_3645_1_393 e) ec99905_3645_1_139 (ec99905_3645_1_698 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_817 e)))) (ec99905_3645_1_698 e ec99905_3645_1_16 (ec99905_3645_1_569 e) (ec99905_3645_1_430 e) (ec99905_3645_1_797 e)) (ec99905_3645_1_540 e)))

private theorem ec99905_3645_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_550 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_554 ec99905_3645_1_550) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_554 ec99905_3645_1_550 Bool.false Bool.false (ec99905_3645_1_895 e)

private theorem ec99905_3645_1_905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_286 ec99905_3645_1_558) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_286 ec99905_3645_1_558 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_748 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_748 e)) (ec99905_3645_1_749 e ec99905_3645_1_2 ec99905_3645_1_55 (ec99905_3645_1_429 e) (ec99905_3645_1_830 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec99905_3645_1_754 e (ec99905_3645_1_569 e) (ec99905_3645_1_563 e) ec99905_3645_1_346 ec99905_3645_1_477 (ec99905_3645_1_747 e ec99905_3645_1_181 (ec99905_3645_1_569 e) (ec99905_3645_1_709 e) (ec99905_3645_1_818 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_3645_1_748 e) (ec99905_3645_1_445 e) (ec99905_3645_1_399 e) ec99905_3645_1_366 ec99905_3645_1_258 (ec99905_3645_1_819 e) (ec99905_3645_1_747 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_3645_1_831 e))) (ec99905_3645_1_540 e))

private theorem ec99905_3645_1_906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_3645_1_111 (ec99905_3645_1_375 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) (Nat.add ec99905_3645_1_308 ec99905_3645_1_427) ec99905_3645_1_111 (ec99905_3645_1_375 e) (ec99905_3645_1_115 ec99905_3645_1_36) (ec99905_3645_1_94 ec99905_3645_1_13) (ec99905_3645_1_544 e ec99905_3645_1_36 ec99905_3645_1_111 (ec99905_3645_1_467 e) (ec99905_3645_1_541 e)) (ec99905_3645_1_545 e ec99905_3645_1_13 (ec99905_3645_1_375 e) ec99905_3645_1_199 (ec99905_3645_1_707 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_3645_1_896 e ec_h0)

private theorem ec99905_3645_1_907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 5119)) ec99905_3645_1_536) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_780 e ec99905_3645_1_536 Bool.false (nat_lit 5119) (ec99905_3645_1_902 e)

private theorem ec99905_3645_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_539 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_522 ec99905_3645_1_539) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_784 e ec99905_3645_1_522 ec99905_3645_1_539 Bool.false Bool.false (ec99905_3645_1_901 e)

private theorem ec99905_3645_1_909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_3645_1_375 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_297 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) (Nat.add ec99905_3645_1_412 ec99905_3645_1_313) (ec99905_3645_1_375 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_297 e)) ec99905_3645_1_176 (Nat.mul (nat_lit 2) ec99905_3645_1_216) (ec99905_3645_1_590 e ec99905_3645_1_10 (ec99905_3645_1_375 e) ec99905_3645_1_183 (ec99905_3645_1_723 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_588 e) (ec99905_3645_1_297 e) ec99905_3645_1_216 (nat_lit 2) (ec99905_3645_1_587 e ec99905_3645_1_33 (ec99905_3645_1_297 e) (ec99905_3645_1_468 e) (ec99905_3645_1_586 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_3645_1_898 e ec_h0)

private theorem ec99905_3645_1_910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_3645_1_375 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_3645_1_297 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_61 (ec99905_3645_1_375 e) (ec99905_3645_1_297 e) (ec99905_3645_1_638 e) (ec99905_3645_1_909 e ec_h0)

private theorem ec99905_3645_1_911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_503 e) (ec99905_3645_1_671 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_373 ec99905_3645_1_333) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_809 e) (ec99905_3645_1_503 e) (ec99905_3645_1_671 e) ec99905_3645_1_373 ec99905_3645_1_333 (ec99905_3645_1_810 e ec99905_3645_1_177 (ec99905_3645_1_503 e) (ec99905_3645_1_799 e) (ec99905_3645_1_832 e)) (ec99905_3645_1_807 e ec99905_3645_1_76 (ec99905_3645_1_671 e) (ec99905_3645_1_740 e) (ec99905_3645_1_849 e))

private theorem ec99905_3645_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_157 (ec99905_3645_1_693 e) (Nat.add ec99905_3645_1_241 ec99905_3645_1_478) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) (nat_lit 0) ec99905_3645_1_173 (ec99905_3645_1_704 e) (ec99905_3645_1_697 e ec99905_3645_1_16 (ec99905_3645_1_569 e) (ec99905_3645_1_430 e) (ec99905_3645_1_797 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_3645_1_903 e)

private theorem ec99905_3645_1_913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) (ec99905_3645_1_912 e)

private theorem ec99905_3645_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_3645_1_109 ec99905_3645_1_274 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_337 ec99905_3645_1_365) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_783 e ec99905_3645_1_109 ec99905_3645_1_274 ec99905_3645_1_337 ec99905_3645_1_365 (ec99905_3645_1_787 e ec99905_3645_1_55 ec99905_3645_1_322 (nat_lit 18446744073709551616) (ec99905_3645_1_770 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9407839477591871325285600)) (ec99905_3645_1_850 e))) (ec99905_3645_1_771 e ec99905_3645_1_77 ec99905_3645_1_274 (ec99905_3645_1_533 e) (ec99905_3645_1_843 e))

private theorem ec99905_3645_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58) (ec99905_3645_1_569 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_595 e).2.2.2 (ec99905_3645_1_913 e)

private theorem ec99905_3645_1_916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_3645_1_569 e) (ec99905_3645_1_596 e) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_596 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) (ec99905_3645_1_596 e) (ec99905_3645_1_912 e)

private theorem ec99905_3645_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_651 e) (Nat.add ec99905_3645_1_195 ec99905_3645_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_3645_1_651 e) ec99905_3645_1_111 (ec99905_3645_1_375 e) ec99905_3645_1_195 ec99905_3645_1_152 (ec99905_3645_1_650 e ec99905_3645_1_10 ec99905_3645_1_111 (ec99905_3645_1_406 e) (ec99905_3645_1_735 e)) (ec99905_3645_1_801 e) (ec99905_3645_1_906 e ec_h0)

private theorem ec99905_3645_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_330 e) ec99905_3645_1_314) (Nat.add ec99905_3645_1_357 ec99905_3645_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_793 e (ec99905_3645_1_330 e) ec99905_3645_1_314 ec99905_3645_1_357 ec99905_3645_1_350 (ec99905_3645_1_771 e ec99905_3645_1_41 (ec99905_3645_1_330 e) ec99905_3645_1_422 (ec99905_3645_1_844 e)) (ec99905_3645_1_853 e)

private theorem ec99905_3645_1_919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_599 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_450 e) ec99905_3645_1_314) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_423 ec99905_3645_1_529) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_783 e (ec99905_3645_1_599 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_450 e) ec99905_3645_1_314) ec99905_3645_1_423 ec99905_3645_1_529 (ec99905_3645_1_770 e ec99905_3645_1_239 (ec99905_3645_1_599 e) (ec99905_3645_1_725 e) (ec99905_3645_1_826 e)) (ec99905_3645_1_861 e)

private theorem ec99905_3645_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_596 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_916 e (ec99905_3645_1_595 e).1

private theorem ec99905_3645_1_921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_3645_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_3645_1_282) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_377 ec99905_3645_1_411) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_794 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_3645_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_3645_1_282) ec99905_3645_1_377 ec99905_3645_1_411 (ec99905_3645_1_779 e ec99905_3645_1_28 ec99905_3645_1_370 (nat_lit 256) (ec99905_3645_1_769 e ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e) (ec99905_3645_1_848 e))) (ec99905_3645_1_798 e (nat_lit 595) (ec99905_3645_1_846 e))

private theorem ec99905_3645_1_922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_377 ec99905_3645_1_411) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_921 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_3645_1_923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_3645_1_596 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_3645_1_445 e))) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_3645_1_596 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_3645_1_445 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_61 (ec99905_3645_1_596 e) (ec99905_3645_1_445 e) (ec99905_3645_1_920 e)

private theorem ec99905_3645_1_924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_3645_1_309 ec99905_3645_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_415 ec99905_3645_1_372) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_791 e ec99905_3645_1_309 ec99905_3645_1_93 ec99905_3645_1_415 ec99905_3645_1_372 (ec99905_3645_1_779 e ec99905_3645_1_282 ec99905_3645_1_394 (nat_lit 100) (ec99905_3645_1_769 e ec99905_3645_1_120 ec99905_3645_1_282 (ec99905_3645_1_589 e) (ec99905_3645_1_840 e))) (ec99905_3645_1_790 e ec99905_3645_1_55 ec99905_3645_1_349 (nat_lit 70) (ec99905_3645_1_854 e))

private theorem ec99905_3645_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_415 ec99905_3645_1_372) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_924 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_3645_1_926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_310 e) ec99905_3645_1_302) (Nat.add ec99905_3645_1_343 ec99905_3645_1_409) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_788 e (ec99905_3645_1_310 e) ec99905_3645_1_302 ec99905_3645_1_343 ec99905_3645_1_409 (ec99905_3645_1_775 e (nat_lit 1) (ec99905_3645_1_310 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2525680)) (ec99905_3645_1_855 e)) (ec99905_3645_1_798 e (nat_lit 8) (ec99905_3645_1_846 e))

private theorem ec99905_3645_1_927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_3645_1_530) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_780 e ec99905_3645_1_530 Bool.false (nat_lit 19) (ec99905_3645_1_922 e)

private theorem ec99905_3645_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 630)) ec99905_3645_1_527) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_780 e ec99905_3645_1_527 Bool.true (nat_lit 630) (ec99905_3645_1_925 e)

private theorem ec99905_3645_1_929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_435 ec99905_3645_1_446) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_435 ec99905_3645_1_446 Bool.false Bool.false (ec99905_3645_1_752 e (ec99905_3645_1_379 e) (ec99905_3645_1_393 e) ec99905_3645_1_281 ec99905_3645_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_3645_1_748 e) (ec99905_3645_1_375 e) ec99905_3645_1_281 (ec99905_3645_1_749 e ec99905_3645_1_34 (ec99905_3645_1_375 e) (ec99905_3645_1_483 e) (ec99905_3645_1_827 e))) (ec99905_3645_1_749 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_3645_1_831 e)) (ec99905_3645_1_359 e)) (ec99905_3645_1_752 e ec99905_3645_1_55 ec99905_3645_1_111 ec99905_3645_1_269 ec99905_3645_1_319 (ec99905_3645_1_747 e ec99905_3645_1_2 ec99905_3645_1_55 (ec99905_3645_1_429 e) (ec99905_3645_1_830 e)) (ec99905_3645_1_749 e ec99905_3645_1_82 ec99905_3645_1_111 (ec99905_3645_1_594 e) (ec99905_3645_1_825 e)) ec99905_3645_1_275)

private theorem ec99905_3645_1_930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_692 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_546 ec99905_3645_1_692) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_546 ec99905_3645_1_692 Bool.false Bool.false (ec99905_3645_1_927 e)

private theorem ec99905_3645_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_3645_1_309 ec99905_3645_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_351 ec99905_3645_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_783 e ec99905_3645_1_309 ec99905_3645_1_93 ec99905_3645_1_351 ec99905_3645_1_332 (ec99905_3645_1_787 e ec99905_3645_1_282 ec99905_3645_1_341 (nat_lit 100) (ec99905_3645_1_770 e ec99905_3645_1_0 ec99905_3645_1_282 ec99905_3645_1_206 (ec99905_3645_1_847 e))) (ec99905_3645_1_789 e ec99905_3645_1_55 ec99905_3645_1_316 (nat_lit 70) (ec99905_3645_1_852 e))

private theorem ec99905_3645_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_351 ec99905_3645_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_931 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_3645_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_636 e) (ec99905_3645_1_629 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_306 ec99905_3645_1_354) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_814 e (ec99905_3645_1_636 e) (ec99905_3645_1_629 e) ec99905_3645_1_306 ec99905_3645_1_354 (ec99905_3645_1_810 e ec99905_3645_1_44 (ec99905_3645_1_636 e) (ec99905_3645_1_714 e) (ec99905_3645_1_856 e)) (ec99905_3645_1_807 e ec99905_3645_1_149 (ec99905_3645_1_629 e) (ec99905_3645_1_763 e) (ec99905_3645_1_839 e))

private theorem ec99905_3645_1_934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_651 e) (Nat.add ec99905_3645_1_410 ec99905_3645_1_289) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_651 e) ec99905_3645_1_410 ec99905_3645_1_289 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_3645_1_651 e) (ec99905_3645_1_445 e) (ec99905_3645_1_434 e) ec99905_3645_1_216 ec99905_3645_1_280 (ec99905_3645_1_650 e ec99905_3645_1_33 (ec99905_3645_1_445 e) (ec99905_3645_1_479 e) (ec99905_3645_1_652 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_3645_1_651 e) (ec99905_3645_1_375 e) ec99905_3645_1_111 ec99905_3645_1_152 ec99905_3645_1_176 (ec99905_3645_1_801 e) (ec99905_3645_1_647 e ec99905_3645_1_10 ec99905_3645_1_111 (ec99905_3645_1_406 e) (ec99905_3645_1_735 e))) (ec99905_3645_1_392 e)) (ec99905_3645_1_917 e ec_h0)

private theorem ec99905_3645_1_935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_306 ec99905_3645_1_354) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_933 e (ec99905_3645_1_597 e)

private theorem ec99905_3645_1_936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_3645_1_501) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_501 Bool.true (nat_lit 2) (ec99905_3645_1_932 e)

private theorem ec99905_3645_1_937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_388 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_330 e) ec99905_3645_1_314) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_441 ec99905_3645_1_506) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_783 e (ec99905_3645_1_388 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_330 e) ec99905_3645_1_314) ec99905_3645_1_441 ec99905_3645_1_506 (ec99905_3645_1_770 e ec99905_3645_1_273 (ec99905_3645_1_388 e) (ec99905_3645_1_761 e) (ec99905_3645_1_776 e)) (ec99905_3645_1_918 e)

private theorem ec99905_3645_1_938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_3645_1_488) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_488 Bool.false (nat_lit 3) (ec99905_3645_1_935 e)

private theorem ec99905_3645_1_939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_3645_1_585 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_310 e) ec99905_3645_1_302) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_459 ec99905_3645_1_520) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_794 e (ec99905_3645_1_585 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_310 e) ec99905_3645_1_302) ec99905_3645_1_459 ec99905_3645_1_520 (ec99905_3645_1_769 e ec99905_3645_1_285 (ec99905_3645_1_585 e) (ec99905_3645_1_746 e) (ec99905_3645_1_773 e)) (ec99905_3645_1_926 e)

private theorem ec99905_3645_1_940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_685 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_508 ec99905_3645_1_685) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_784 e ec99905_3645_1_508 ec99905_3645_1_685 Bool.true Bool.false (ec99905_3645_1_936 e)

private theorem ec99905_3645_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_3645_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_375 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) (Nat.add ec99905_3645_1_410 ec99905_3645_1_289) (ec99905_3645_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_375 e)) ec99905_3645_1_222 (Nat.mul (nat_lit 2) ec99905_3645_1_130) (ec99905_3645_1_647 e ec99905_3645_1_33 (ec99905_3645_1_445 e) (ec99905_3645_1_479 e) (ec99905_3645_1_652 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_651 e) (ec99905_3645_1_375 e) ec99905_3645_1_130 (nat_lit 2) (ec99905_3645_1_650 e (nat_lit 1) (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_3645_1_765 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_3645_1_934 e ec_h0)

private theorem ec99905_3645_1_942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_637 e) ec99905_3645_1_324) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_385 ec99905_3645_1_555) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_791 e (ec99905_3645_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_637 e) ec99905_3645_1_324) ec99905_3645_1_385 ec99905_3645_1_555 (ec99905_3645_1_769 e ec99905_3645_1_87 (ec99905_3645_1_344 e) (ec99905_3645_1_486 e) (ec99905_3645_1_845 e)) (ec99905_3645_1_874 e)

private theorem ec99905_3645_1_943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_331 ec99905_3645_1_353) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_754 e (ec99905_3645_1_596 e) (ec99905_3645_1_569 e) ec99905_3645_1_331 ec99905_3645_1_353 (ec99905_3645_1_747 e ec99905_3645_1_135 (ec99905_3645_1_596 e) (ec99905_3645_1_643 e) (ec99905_3645_1_822 e)) (ec99905_3645_1_749 e ec99905_3645_1_181 (ec99905_3645_1_569 e) (ec99905_3645_1_709 e) (ec99905_3645_1_818 e)) (ec99905_3645_1_915 e)

private theorem ec99905_3645_1_944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_671 e) (ec99905_3645_1_672 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_336 ec99905_3645_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_814 e (ec99905_3645_1_671 e) (ec99905_3645_1_672 e) ec99905_3645_1_336 ec99905_3645_1_264 (ec99905_3645_1_810 e ec99905_3645_1_76 (ec99905_3645_1_671 e) (ec99905_3645_1_740 e) (ec99905_3645_1_849 e)) (ec99905_3645_1_863 e)

private theorem ec99905_3645_1_945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_284 ec99905_3645_1_311) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_867 e (ec99905_3645_1_807 e ec99905_3645_1_44 (ec99905_3645_1_636 e) (ec99905_3645_1_714 e) (ec99905_3645_1_856 e))

private theorem ec99905_3645_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) ec99905_3645_1_634 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_499 ec99905_3645_1_634) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_499 ec99905_3645_1_634 Bool.false Bool.true (ec99905_3645_1_943 e)

private theorem ec99905_3645_1_947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_336 ec99905_3645_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_944 e (ec99905_3645_1_739 e)

private theorem ec99905_3645_1_948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_284 ec99905_3645_1_311) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_945 e (ec99905_3645_1_732 e)

private theorem ec99905_3645_1_949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_3645_1_456) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_456 Bool.false (nat_lit 1) (ec99905_3645_1_947 e)

private theorem ec99905_3645_1_950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_3645_1_462) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_462 Bool.false (nat_lit 3) (ec99905_3645_1_948 e)

private theorem ec99905_3645_1_951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_528 ec99905_3645_1_561) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_893 e ec_h0 (ec99905_3645_1_781 e ec99905_3645_1_553 Bool.false (nat_lit 99) (ec99905_3645_1_792 e (ec99905_3645_1_580 e) (ec99905_3645_1_599 e) ec99905_3645_1_413 ec99905_3645_1_421 (ec99905_3645_1_770 e ec99905_3645_1_219 (ec99905_3645_1_580 e) (ec99905_3645_1_687 e) (ec99905_3645_1_829 e)) (ec99905_3645_1_771 e ec99905_3645_1_239 (ec99905_3645_1_599 e) (ec99905_3645_1_725 e) (ec99905_3645_1_826 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_3645_1_575 e) (ec99905_3645_1_596 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_toNat (ec99905_3645_1_560 e)))))

private theorem ec99905_3645_1_952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_310 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_103 e) ec99905_3645_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_340 ec99905_3645_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_778 e (ec99905_3645_1_310 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_103 e) ec99905_3645_1_28) ec99905_3645_1_340 ec99905_3645_1_526 (ec99905_3645_1_769 e (nat_lit 1) (ec99905_3645_1_310 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2525680)) (ec99905_3645_1_855 e)) (ec99905_3645_1_899 e)

private theorem ec99905_3645_1_953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_340 ec99905_3645_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_952 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_3645_1_290 e) (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 1) (ec99905_3645_1_277 e) ((by decide +kernel))).1 (ec99905_3645_1_492 e ec_h0))

private theorem ec99905_3645_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) ec99905_3645_1_504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_481 ec99905_3645_1_504) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_813 e ec99905_3645_1_481 ec99905_3645_1_504 Bool.false Bool.false (ec99905_3645_1_950 e)

private theorem ec99905_3645_1_955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 5119)) ec99905_3645_1_600) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_780 e ec99905_3645_1_600 Bool.false (nat_lit 5119) (ec99905_3645_1_953 e ec_h0)

private theorem ec99905_3645_1_956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_3645_1_445 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_3645_1_375 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_38 (nat_lit 1) (ec99905_3645_1_445 e) (ec99905_3645_1_375 e) (ec99905_3645_1_835 e) (ec99905_3645_1_941 e ec_h0)

private theorem ec99905_3645_1_957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_672 e) (ec99905_3645_1_640 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_271 ec99905_3645_1_307) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_888 e (ec99905_3645_1_865 e)

private theorem ec99905_3645_1_958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_271 ec99905_3645_1_307) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_957 e (ec99905_3645_1_660 e)

private theorem ec99905_3645_1_959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_337 ec99905_3645_1_365) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_914 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec99905_3645_1_274 ec99905_3645_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec99905_3645_1_274 ec99905_3645_1_109) ec99905_3645_1_296 ec99905_3645_1_390 (ec99905_3645_1_38 (nat_lit 64) ec99905_3645_1_274 ec99905_3645_1_55 ec99905_3645_1_279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 (Nat.add ec99905_3645_1_500 ec99905_3645_1_489) ec99905_3645_1_390 ec99905_3645_1_296 (Nat.add ec99905_3645_1_217 ec99905_3645_1_257) (ec99905_3645_1_169 ec99905_3645_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec99905_3645_1_610 ec99905_3645_1_99 ec99905_3645_1_303 ec99905_3645_1_217 ec99905_3645_1_257 (ec99905_3645_1_607 ec99905_3645_1_1 ec99905_3645_1_99 ec99905_3645_1_192 ec99905_3645_1_759) (ec99905_3645_1_619 ec99905_3645_1_282 ec99905_3645_1_245 (nat_lit 64) (ec99905_3645_1_607 ec99905_3645_1_31 ec99905_3645_1_282 ec99905_3645_1_326 ec99905_3645_1_730))) (ec99905_3645_1_612 ec99905_3645_1_73 ec99905_3645_1_296 ec99905_3645_1_496 ec99905_3645_1_616) (nat_lit 9) ((by decide +kernel)) (ec99905_3645_1_623 ec99905_3645_1_500 ec99905_3645_1_489 Bool.true Bool.true (ec99905_3645_1_623 ec99905_3645_1_261 ec99905_3645_1_401 Bool.false Bool.true (ec99905_3645_1_622 ec99905_3645_1_242 Bool.false (nat_lit 9) (ec99905_3645_1_625 ec99905_3645_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_227 (nat_lit 0) (ec99905_3645_1_612 ec99905_3645_1_1 ec99905_3645_1_99 ec99905_3645_1_192 ec99905_3645_1_759) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99905_3645_1_610) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_3645_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec99905_3645_1_622 ec99905_3645_1_382 Bool.true (nat_lit 63) (ec99905_3645_1_624 ec99905_3645_1_300 ec99905_3645_1_96 ec99905_3645_1_252 ec99905_3645_1_229 (ec99905_3645_1_621 ec99905_3645_1_282 ec99905_3645_1_244 (nat_lit 10) (ec99905_3645_1_612 ec99905_3645_1_31 ec99905_3645_1_282 ec99905_3645_1_326 ec99905_3645_1_730)) (ec99905_3645_1_619 ec99905_3645_1_55 ec99905_3645_1_186 (nat_lit 7) ec99905_3645_1_803) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 (Nat.add ec99905_3645_1_185 ec99905_3645_1_153) ec99905_3645_1_300 ec99905_3645_1_96 (Nat.mul (nat_lit 10) ec99905_3645_1_165) (Nat.mul (nat_lit 7) ec99905_3645_1_81) (ec99905_3645_1_465 ec99905_3645_1_282 ec99905_3645_1_165 (nat_lit 10) (ec99905_3645_1_454 ec99905_3645_1_22 ec99905_3645_1_282 ec99905_3645_1_175 ec99905_3645_1_453)) (ec99905_3645_1_458 ec99905_3645_1_55 ec99905_3645_1_81 (nat_lit 7) (ec99905_3645_1_452 (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_3645_1_676)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_3645_1_451 ec99905_3645_1_309 ec99905_3645_1_93 ec99905_3645_1_185 ec99905_3645_1_153 (ec99905_3645_1_458 ec99905_3645_1_282 ec99905_3645_1_144 (nat_lit 100) (ec99905_3645_1_452 ec99905_3645_1_22 ec99905_3645_1_282 ec99905_3645_1_175 ec99905_3645_1_453)) (ec99905_3645_1_465 ec99905_3645_1_55 ec99905_3645_1_85 (nat_lit 70) (ec99905_3645_1_454 (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_3645_1_676)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec99905_3645_1_623 ec99905_3645_1_400 ec99905_3645_1_249 Bool.false Bool.true (ec99905_3645_1_622 ec99905_3645_1_383 Bool.false (nat_lit 9) (ec99905_3645_1_625 ec99905_3645_1_104 ec99905_3645_1_296 ec99905_3645_1_221 ec99905_3645_1_259 (ec99905_3645_1_621 ec99905_3645_1_55 ec99905_3645_1_178 (nat_lit 100) (ec99905_3645_1_612 (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec99905_3645_1_796)) (ec99905_3645_1_607 ec99905_3645_1_73 ec99905_3645_1_296 ec99905_3645_1_496 ec99905_3645_1_616) ec99905_3645_1_694)) (ec99905_3645_1_622 ec99905_3645_1_232 Bool.true (nat_lit 551) (ec99905_3645_1_624 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99905_3645_1_610) ec99905_3645_1_803 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec99905_3645_1_960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_3645_1_448) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_448 Bool.false (nat_lit 1) (ec99905_3645_1_958 e)

private theorem ec99905_3645_1_961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 127499)) ec99905_3645_1_507) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_507 Bool.true (nat_lit 127499) (ec99905_3645_1_959 e)

private theorem ec99905_3645_1_962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_710 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_511 ec99905_3645_1_710) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_784 e ec99905_3645_1_511 ec99905_3645_1_710 Bool.true Bool.true (ec99905_3645_1_961 e)

private theorem ec99905_3645_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_556 ec99905_3645_1_584) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_556 ec99905_3645_1_584 Bool.false Bool.false (ec99905_3645_1_752 e (ec99905_3645_1_434 e) (ec99905_3645_1_445 e) ec99905_3645_1_464 ec99905_3645_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_3645_1_748 e) (ec99905_3645_1_375 e) ec99905_3645_1_111 ec99905_3645_1_291 ec99905_3645_1_315 (ec99905_3645_1_747 e ec99905_3645_1_34 (ec99905_3645_1_375 e) (ec99905_3645_1_483 e) (ec99905_3645_1_827 e)) (ec99905_3645_1_747 e ec99905_3645_1_82 ec99905_3645_1_111 (ec99905_3645_1_594 e) (ec99905_3645_1_825 e))) (ec99905_3645_1_819 e) (ec99905_3645_1_392 e)) (ec99905_3645_1_929 e)

private theorem ec99905_3645_1_964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_522 ec99905_3645_1_539) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_908 e (ec99905_3645_1_887 e)

private theorem ec99905_3645_1_965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_389 ec99905_3645_1_534) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_389 ec99905_3645_1_534 Bool.true Bool.true (ec99905_3645_1_780 e ec99905_3645_1_364 Bool.true (nat_lit 467829) (ec99905_3645_1_791 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_349 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_772 e)) (ec99905_3645_1_854 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99905_3645_1_928 e)

private theorem ec99905_3645_1_966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_729 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_682 ec99905_3645_1_729) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_784 e ec99905_3645_1_682 ec99905_3645_1_729 Bool.false Bool.true (ec99905_3645_1_964 e)

private theorem ec99905_3645_1_967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_554 ec99905_3645_1_550) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_904 e (ec99905_3645_1_907 e)

private theorem ec99905_3645_1_968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_441 ec99905_3645_1_506) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_937 e (ec99905_3645_1_910 e ec_h0)

private theorem ec99905_3645_1_969 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_3645_1_633) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_781 e ec99905_3645_1_633 Bool.true (nat_lit 99) (ec99905_3645_1_968 e ec_h0)

private theorem ec99905_3645_1_970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_659 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_639 ec99905_3645_1_659) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_639 ec99905_3645_1_659 Bool.true Bool.true (ec99905_3645_1_969 e ec_h0)

private theorem ec99905_3645_1_971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_531 ec99905_3645_1_469) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_813 e ec99905_3645_1_531 ec99905_3645_1_469 Bool.false Bool.false (ec99905_3645_1_815 e (ec99905_3645_1_317 e) (ec99905_3645_1_502 e) ec99905_3645_1_395 ec99905_3645_1_398 (ec99905_3645_1_810 e ec99905_3645_1_236 (ec99905_3645_1_317 e) (ec99905_3645_1_805 e) (ec99905_3645_1_808 e)) (ec99905_3645_1_812 e (ec99905_3645_1_494 e) ec99905_3645_1_386 (nat_lit 2) (ec99905_3645_1_807 e ec99905_3645_1_233 (ec99905_3645_1_494 e) (ec99905_3645_1_802 e) (ec99905_3645_1_823 e))) (ec99905_3645_1_689 e)) (ec99905_3645_1_960 e)

private theorem ec99905_3645_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_525 ec99905_3645_1_480) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_885 e (ec99905_3645_1_949 e)

private theorem ec99905_3645_1_973 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_499 ec99905_3645_1_634) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_946 e (ec99905_3645_1_905 e)

private theorem ec99905_3645_1_974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) ec99905_3645_1_642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_668 ec99905_3645_1_642) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_813 e ec99905_3645_1_668 ec99905_3645_1_642 Bool.false Bool.false (ec99905_3645_1_971 e)

private theorem ec99905_3645_1_975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) ec99905_3645_1_690 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_688 ec99905_3645_1_690) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_688 ec99905_3645_1_690 Bool.true Bool.false (ec99905_3645_1_973 e)

private theorem ec99905_3645_1_976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_559 ec99905_3645_1_615) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_889 e ec_h0 (ec99905_3645_1_955 e ec_h0)

private theorem ec99905_3645_1_977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_582 ec99905_3645_1_641) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_582 ec99905_3645_1_641 Bool.false Bool.true (ec99905_3645_1_780 e ec99905_3645_1_572 Bool.false (nat_lit 5119) (ec99905_3645_1_794 e (ec99905_3645_1_170 e) (ec99905_3645_1_103 e) ec99905_3645_1_449 ec99905_3645_1_404 (ec99905_3645_1_769 e ec99905_3645_1_265 (ec99905_3645_1_170 e) (ec99905_3645_1_738 e) (ec99905_3645_1_820 e)) (ec99905_3645_1_841 e) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_3645_1_112 e) (ec99905_3645_1_62 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_3645_1_32 e) (ec99905_3645_1_9 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.b_le (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_108 (ec99905_3645_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_3645_1_108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_3645_1_108 ec99905_3645_1_55 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_3645_1_30))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_3645_1_30 (ec99905_3645_1_32 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.b_pos (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e))).1)))) (ec99905_3645_1_965 e)

private theorem ec99905_3645_1_978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_436 ec99905_3645_1_537) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_897 e (ec99905_3645_1_956 e ec_h0)

private theorem ec99905_3645_1_979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_3645_1_661) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_781 e ec99905_3645_1_661 Bool.false (nat_lit 99) (ec99905_3645_1_978 e ec_h0)

private theorem ec99905_3645_1_980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_716 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_705 ec99905_3645_1_716) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_705 ec99905_3645_1_716 Bool.true Bool.false (ec99905_3645_1_977 e)

private theorem ec99905_3645_1_981 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_581 ec99905_3645_1_686) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_581 ec99905_3645_1_686 Bool.false Bool.false (ec99905_3645_1_780 e ec99905_3645_1_571 Bool.false (nat_lit 5119) (ec99905_3645_1_785 e ec99905_3645_1_263 ec99905_3645_1_296 ec99905_3645_1_442 ec99905_3645_1_418 (ec99905_3645_1_769 e ec99905_3645_1_255 ec99905_3645_1_263 (ec99905_3645_1_733 e) (ec99905_3645_1_824 e)) (ec99905_3645_1_775 e ec99905_3645_1_230 ec99905_3645_1_296 (ec99905_3645_1_683 e) (ec99905_3645_1_833 e)) ec99905_3645_1_278)) (ec99905_3645_1_967 e)

private theorem ec99905_3645_1_982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_362 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_665 ec99905_3645_1_362) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_665 ec99905_3645_1_362 Bool.false Bool.true (ec99905_3645_1_979 e ec_h0)

private theorem ec99905_3645_1_983 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_508 ec99905_3645_1_685) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_940 e (ec99905_3645_1_951 e ec_h0)

private theorem ec99905_3645_1_984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_481 ec99905_3645_1_504) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_954 e (ec99905_3645_1_938 e)

private theorem ec99905_3645_1_985 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_665 ec99905_3645_1_362) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_982 e ec_h0 (ec99905_3645_1_781 e ec99905_3645_1_339 Bool.true (nat_lit 2351959869397967831039789) (ec99905_3645_1_783 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_774 e)) (ec99905_3645_1_852 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec99905_3645_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_708 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_684 ec99905_3645_1_708) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_684 ec99905_3645_1_708 Bool.true Bool.true (ec99905_3645_1_985 e ec_h0)

private theorem ec99905_3645_1_987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_546 ec99905_3645_1_692) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_930 e (ec99905_3645_1_976 e ec_h0)

private theorem ec99905_3645_1_988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_745 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_724 ec99905_3645_1_745) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_782 e ec99905_3645_1_724 ec99905_3645_1_745 Bool.false Bool.true (ec99905_3645_1_987 e ec_h0)

private theorem ec99905_3645_1_989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_688 ec99905_3645_1_690) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_975 e (ec99905_3645_1_963 e)

private theorem ec99905_3645_1_990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_596 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_445 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) (Nat.add ec99905_3645_1_688 ec99905_3645_1_690) (ec99905_3645_1_596 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_445 e)) (ec99905_3645_1_246 ec99905_3645_1_135) (Nat.mul (nat_lit 2) ec99905_3645_1_368) (ec99905_3645_1_749 e ec99905_3645_1_135 (ec99905_3645_1_596 e) (ec99905_3645_1_643 e) (ec99905_3645_1_822 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_3645_1_748 e) (ec99905_3645_1_445 e) ec99905_3645_1_368 (nat_lit 2) (ec99905_3645_1_747 e ec99905_3645_1_224 (ec99905_3645_1_445 e) (ec99905_3645_1_734 e) (ec99905_3645_1_750 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_3645_1_989 e)

private theorem ec99905_3645_1_991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_705 ec99905_3645_1_716) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_980 e (ec99905_3645_1_981 e)

private theorem ec99905_3645_1_992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_668 ec99905_3645_1_642) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_974 e (ec99905_3645_1_984 e)

private theorem ec99905_3645_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_800 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_760 ec99905_3645_1_800) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_760 ec99905_3645_1_800 Bool.true Bool.true (ec99905_3645_1_991 e)

private theorem ec99905_3645_1_994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_3645_1_596 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_3645_1_445 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_923 e (ec99905_3645_1_990 e)

private theorem ec99905_3645_1_995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_684 ec99905_3645_1_708) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_986 e ec_h0 (ec99905_3645_1_983 e ec_h0)

private theorem ec99905_3645_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_757 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_742 ec99905_3645_1_757 Bool.true Bool.true (ec99905_3645_1_995 e ec_h0)

private theorem ec99905_3645_1_997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_423 ec99905_3645_1_529) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_919 e (ec99905_3645_1_994 e)

private theorem ec99905_3645_1_998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_3645_1_644) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_644 Bool.true (nat_lit 99) (ec99905_3645_1_997 e)

private theorem ec99905_3645_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_639 ec99905_3645_1_659) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_970 e ec_h0 (ec99905_3645_1_998 e)

private theorem ec99905_3645_1_1000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_511 ec99905_3645_1_710) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_962 e (ec99905_3645_1_999 e ec_h0)

private theorem ec99905_3645_1_1001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_682 ec99905_3645_1_729) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_966 e (ec99905_3645_1_1000 e ec_h0)

private theorem ec99905_3645_1_1002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_996 e ec_h0 (ec99905_3645_1_1001 e ec_h0)

private theorem ec99905_3645_1_1003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_883 e (ec99905_3645_1_1002 e ec_h0)

private theorem ec99905_3645_1_1004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_497 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_669 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_3645_1_497 e) (ec99905_3645_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_3645_1_669 e) (ec99905_3645_1_497 e) h) (ec99905_3645_1_495 e).1

private theorem ec99905_3645_1_1005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_629 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_636 e) (ec99905_3645_1_629 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) (Nat.add ec99905_3645_1_132 ec99905_3645_1_272) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_635 e) (nat_lit 0) ec99905_3645_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_3645_1_718 e)) (ec99905_3645_1_721 e ec99905_3645_1_16 (ec99905_3645_1_635 e) (ec99905_3645_1_674 e) (ec99905_3645_1_720 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_718 e) ec99905_3645_1_132 ec99905_3645_1_272 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_3645_1_718 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_672 e) (nat_lit 0) ec99905_3645_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_718 e)) (ec99905_3645_1_719 e (nat_lit 1) (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_804 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_671 e) (ec99905_3645_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_503 e) (ec99905_3645_1_671 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_494 e) (ec99905_3645_1_503 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) (Nat.add ec99905_3645_1_188 ec99905_3645_1_267) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_494 e) (nat_lit 0) ec99905_3645_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_3645_1_603 e)) (ec99905_3645_1_601 e (nat_lit 1) (ec99905_3645_1_494 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_728 e)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_3645_1_603 e) ec99905_3645_1_188 ec99905_3645_1_267 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_3645_1_603 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_317 e) (nat_lit 0) ec99905_3645_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_3645_1_603 e)) (ec99905_3645_1_602 e ec99905_3645_1_16 (ec99905_3645_1_317 e) (ec99905_3645_1_509 e) (ec99905_3645_1_604 e)) ((ec99905_3645_1_247 e).1 (ec99905_3645_1_29 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_3645_1_603 e) (ec99905_3645_1_317 e) (ec99905_3645_1_502 e) ec99905_3645_1_146 ec99905_3645_1_124 (ec99905_3645_1_601 e ec99905_3645_1_16 (ec99905_3645_1_317 e) (ec99905_3645_1_509 e) (ec99905_3645_1_604 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_3645_1_603 e) (ec99905_3645_1_494 e) ec99905_3645_1_67 (nat_lit 2) (ec99905_3645_1_602 e (nat_lit 1) (ec99905_3645_1_494 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_728 e))) (ec99905_3645_1_689 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_3645_1_503 e) (ec99905_3645_1_494 e) (ec99905_3645_1_498 e))) (ec99905_3645_1_1004 e h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_3645_1_671 e) (ec99905_3645_1_672 e) (ec99905_3645_1_739 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_3645_1_718 e) (ec99905_3645_1_672 e) (ec99905_3645_1_640 e) ec99905_3645_1_86 ec99905_3645_1_182 (ec99905_3645_1_721 e (nat_lit 1) (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_804 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_3645_1_718 e) (ec99905_3645_1_635 e) ec99905_3645_1_137 (nat_lit 2) (ec99905_3645_1_719 e ec99905_3645_1_16 (ec99905_3645_1_635 e) (ec99905_3645_1_674 e) (ec99905_3645_1_720 e))) (ec99905_3645_1_660 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) (ec99905_3645_1_732 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_3645_1_636 e) (ec99905_3645_1_629 e) (ec99905_3645_1_597 e))

private theorem ec99905_3645_1_1006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (Nat.add ec99905_3645_1_760 ec99905_3645_1_800) (ec99905_3645_1_993 e (ec99905_3645_1_988 e ec_h0 (ec99905_3645_1_782 e ec99905_3645_1_681 ec99905_3645_1_712 Bool.false Bool.true (ec99905_3645_1_780 e ec99905_3645_1_680 Bool.false (nat_lit 5119) (ec99905_3645_1_778 e (ec99905_3645_1_637 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_170 e) (ec99905_3645_1_585 e)) ec99905_3645_1_439 ec99905_3645_1_598 (ec99905_3645_1_769 e ec99905_3645_1_240 (ec99905_3645_1_637 e) (ec99905_3645_1_696 e) (ec99905_3645_1_828 e)) (ec99905_3645_1_788 e (ec99905_3645_1_170 e) (ec99905_3645_1_585 e) ec99905_3645_1_447 ec99905_3645_1_461 (ec99905_3645_1_775 e ec99905_3645_1_265 (ec99905_3645_1_170 e) (ec99905_3645_1_738 e) (ec99905_3645_1_820 e)) (ec99905_3645_1_775 e ec99905_3645_1_285 (ec99905_3645_1_585 e) (ec99905_3645_1_746 e) (ec99905_3645_1_773 e))) ((ec99905_3645_1_618 e).2.2.2.2.2.1 (ec99905_3645_1_1005 e h)))) (ec99905_3645_1_782 e ec99905_3645_1_664 ec99905_3645_1_663 Bool.true Bool.false (ec99905_3645_1_780 e ec99905_3645_1_656 Bool.true (nat_lit 5119) (ec99905_3645_1_942 e (ec99905_3645_1_46 (nat_lit 2) (ec99905_3645_1_317 e) (ec99905_3645_1_629 e) ((ec99905_3645_1_250 e).1 (ec99905_3645_1_492 e ec_h0)) (ec99905_3645_1_873 e (ec99905_3645_1_813 e ec99905_3645_1_695 ec99905_3645_1_711 Bool.true Bool.false (ec99905_3645_1_813 e ec99905_3645_1_510 ec99905_3645_1_666 Bool.true Bool.false (ec99905_3645_1_816 e ec99905_3645_1_505 Bool.true (nat_lit 1) (ec99905_3645_1_911 e (ec99905_3645_1_1004 e h))) (ec99905_3645_1_972 e)) (ec99905_3645_1_992 e)))))) (ec99905_3645_1_780 e ec99905_3645_1_657 Bool.false (nat_lit 5119) (ec99905_3645_1_939 e (ec99905_3645_1_38 (nat_lit 8) (ec99905_3645_1_580 e) (ec99905_3645_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_3645_1_580 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_3645_1_580 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_3645_1_629 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec99905_3645_1_618 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_3645_1_32 e)).1) (ec99905_3645_1_1005 e h))) (ec99905_3645_1_1003 e ec_h0)))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma guess_size :
    (Fintype.card e.Guess : ℝ) ≤ exp ((e.s:ℝ)^3 / 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Int.card_Icc]
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e)) (ec99905_3645_1_1006 e ec_h0)))

lemma format_sector_oai :
    (Fintype.card e.Sector : ℝ) ≤ exp ((e.s:ℝ)^3) *
      Fintype.card e.Idle * (e.k:ℝ)^Fintype.card e.B := by
  rw [Fintype.card_congr e.sectorEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  have aux : (e.deg:ℝ)^Fintype.card e.B ≤ _ :=
    le_trans (by gcongr; simp)
      (e.format_aux (Fintype.card e.B) (by have := e.valid.b_le; omega))
  push_cast
  refine le_trans (mul_le_mul aux (mul_le_mul_of_nonneg_left e.guess_size (by positivity))
    (by positivity) (by positivity)) ?_
  nth_rw 3 [show (e.s:ℝ)^3 = (e.s:ℝ)^3/2 + (e.s:ℝ)^3/2 by ring]
  rw [Real.exp_add]
  exact le_of_eq (by ring)

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.format_sector_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.format_sector_oai
