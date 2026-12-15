-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.degree_lt_edge
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:39:38.071375+00:00
-- url     : https://prove2.me/submissions/e6ee7668-702a-46b4-a9ea-bc23bb072d87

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
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_2c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_87.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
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
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem natNLt (a b : ℕ) (h : ¬a < b) : (b : ℝ) ≤ a := natLe b a (le_of_not_gt h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec99905_6761_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (@OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0).2

private theorem ec99905_6761_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_6761_1_16 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_6761_1_16 e)

private theorem ec99905_6761_1_19 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_6761_1_16 e)

private theorem ec99905_6761_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) c) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_6761_1_16 e)

private theorem ec99905_6761_1_24 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_6761_1_16 e)

private theorem ec99905_6761_1_26 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_16 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_6761_1_16 e)

private theorem ec99905_6761_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_6761_1_14 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) ec99905_6761_1_14) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_16 e) c) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_6761_1_16 e) ec99905_6761_1_14

private theorem ec99905_6761_1_55 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_53 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_53 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_6761_1_53 e)

private theorem ec99905_6761_1_58 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_57 e) (ec99905_6761_1_57 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_6761_1_57 e)

private theorem ec99905_6761_1_84 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_78 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6761_1_78 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_6761_1_78 e)

private theorem ec99905_6761_1_85 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_81 e) (ec99905_6761_1_81 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_6761_1_81 e)

private theorem ec99905_6761_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_89 e) (ec99905_6761_1_89 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_6761_1_89 e)

private theorem ec99905_6761_1_102 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) ec99905_6761_1_10 (ec99905_6761_1_94 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)

private theorem ec99905_6761_1_103 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6761_1_10 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)

private theorem ec99905_6761_1_107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6761_1_10 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)

private theorem ec99905_6761_1_109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_104 e) (ec99905_6761_1_104 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_6761_1_104 e)

private theorem ec99905_6761_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_6761_1_63 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 20) (ec99905_6761_1_27 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_6761_1_63 e) (ec99905_6761_1_27 e) Bool.false (nat_lit 20) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_6761_1_28 (ec99905_6761_1_27 e) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_6761_1_7))

private theorem ec99905_6761_1_131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) ec99905_6761_1_0 (ec99905_6761_1_40 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) ec99905_6761_1_0 (ec99905_6761_1_63 e) (ec99905_6761_1_40 e) (ec99905_6761_1_102 e)

private theorem ec99905_6761_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6761_1_44 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)

private theorem ec99905_6761_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6761_1_44 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)

private theorem ec99905_6761_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)

private theorem ec99905_6761_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) ec99905_6761_1_44 (ec99905_6761_1_140 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)

private theorem ec99905_6761_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_6761_1_145 e)

private theorem ec99905_6761_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6761_1_145 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6761_1_145 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_6761_1_145 e)

private theorem ec99905_6761_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_6761_1_145 e)

private theorem ec99905_6761_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6761_1_145 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6761_1_145 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_6761_1_145 e)

private theorem ec99905_6761_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)) (ec99905_6761_1_89 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6761_1_44 ec99905_6761_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_142 e ec99905_6761_1_42 (ec99905_6761_1_89 e) (ec99905_6761_1_139 e) (ec99905_6761_1_144 e)

private theorem ec99905_6761_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) ec99905_6761_1_42 (ec99905_6761_1_139 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_143 e ec99905_6761_1_42 (ec99905_6761_1_89 e) (ec99905_6761_1_139 e) (ec99905_6761_1_144 e)

private theorem ec99905_6761_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) ec99905_6761_1_41 (ec99905_6761_1_137 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_143 e ec99905_6761_1_41 (ec99905_6761_1_95 e) (ec99905_6761_1_137 e) (ec99905_6761_1_151 e)

private theorem ec99905_6761_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) ec99905_6761_1_36 (ec99905_6761_1_135 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_143 e ec99905_6761_1_36 (ec99905_6761_1_75 e) (ec99905_6761_1_135 e) (ec99905_6761_1_152 e)

private theorem ec99905_6761_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) ec99905_6761_1_34 (ec99905_6761_1_134 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_143 e ec99905_6761_1_34 (ec99905_6761_1_81 e) (ec99905_6761_1_134 e) (ec99905_6761_1_153 e)

private theorem ec99905_6761_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) ec99905_6761_1_20 (ec99905_6761_1_130 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_143 e ec99905_6761_1_20 (ec99905_6761_1_98 e) (ec99905_6761_1_130 e) (ec99905_6761_1_154 e)

private theorem ec99905_6761_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)) (ec99905_6761_1_57 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6761_1_44 ec99905_6761_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_142 e ec99905_6761_1_12 (ec99905_6761_1_57 e) (ec99905_6761_1_127 e) (ec99905_6761_1_155 e)

private theorem ec99905_6761_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) ec99905_6761_1_12 (ec99905_6761_1_127 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_143 e ec99905_6761_1_12 (ec99905_6761_1_57 e) (ec99905_6761_1_127 e) (ec99905_6761_1_155 e)

private theorem ec99905_6761_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) ec99905_6761_1_2 (ec99905_6761_1_112 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_143 e ec99905_6761_1_2 (ec99905_6761_1_80 e) (ec99905_6761_1_112 e) (ec99905_6761_1_157 e)

private theorem ec99905_6761_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_66 ec99905_6761_1_50) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_149 e (ec99905_6761_1_98 e) (ec99905_6761_1_104 e) ec99905_6761_1_66 ec99905_6761_1_50 (ec99905_6761_1_141 e ec99905_6761_1_20 (ec99905_6761_1_98 e) (ec99905_6761_1_130 e) (ec99905_6761_1_154 e)) (ec99905_6761_1_142 e (nat_lit 1) (ec99905_6761_1_104 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360)) (ec99905_6761_1_158 e)) (ec99905_6761_1_19 e (ec99905_6761_1_78 e) (ec99905_6761_1_87 e) (ec99905_6761_1_98 e) (ec99905_6761_1_104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_6761_1_38 e (ec99905_6761_1_78 e)) (ec99905_6761_1_98 e) (ec99905_6761_1_116 e) (ec99905_6761_1_17 e (ec99905_6761_1_78 e) (ec99905_6761_1_51 e) (ec99905_6761_1_97 e) (ec99905_6761_1_116 e) (ec99905_6761_1_26 e) (ec99905_6761_1_84 e) (ec99905_6761_1_39 e (ec99905_6761_1_97 e) (ec99905_6761_1_97 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_6761_1_97 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_6761_1_78 e) (ec99905_6761_1_16 e) (ec99905_6761_1_97 e) (ec99905_6761_1_51 e) (ec99905_6761_1_116 e) (ec99905_6761_1_84 e) (ec99905_6761_1_26 e) (ec99905_6761_1_23 e (ec99905_6761_1_97 e) ec99905_6761_1_14 (ec99905_6761_1_97 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_6761_1_97 e))))) (ec99905_6761_1_109 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_6761_1_11 (ec99905_6761_1_45 e)))

private theorem ec99905_6761_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) ec99905_6761_1_91 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_111 ec99905_6761_1_91) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_148 e ec99905_6761_1_111 ec99905_6761_1_91 Bool.false Bool.true (ec99905_6761_1_146 e ec99905_6761_1_108 Bool.false (nat_lit 4) (ec99905_6761_1_149 e (ec99905_6761_1_104 e) (ec99905_6761_1_88 e) ec99905_6761_1_48 ec99905_6761_1_74 (ec99905_6761_1_141 e (nat_lit 1) (ec99905_6761_1_104 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360)) (ec99905_6761_1_158 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_6761_1_145 e) (ec99905_6761_1_81 e) ec99905_6761_1_69 (nat_lit 4) (ec99905_6761_1_142 e ec99905_6761_1_34 (ec99905_6761_1_81 e) (ec99905_6761_1_134 e) (ec99905_6761_1_153 e))) (ec99905_6761_1_19 e (ec99905_6761_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_6761_1_52 e)) (ec99905_6761_1_104 e) (ec99905_6761_1_88 e) (ec99905_6761_1_109 e) (ec99905_6761_1_24 e (nat_lit 4) (ec99905_6761_1_52 e) (ec99905_6761_1_81 e) (ec99905_6761_1_85 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_6761_1_87 e) (ec99905_6761_1_52 e) Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_6761_1_30 (ec99905_6761_1_52 e) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_6761_1_11))))))

private theorem ec99905_6761_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.mul (Nat.succ (nat_lit 4)) ec99905_6761_1_99) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_146 e ec99905_6761_1_99 Bool.false (nat_lit 4) (ec99905_6761_1_159 e)

private theorem ec99905_6761_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_81 e) (ec99905_6761_1_96 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_67 ec99905_6761_1_101) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_149 e (ec99905_6761_1_81 e) (ec99905_6761_1_96 e) ec99905_6761_1_67 ec99905_6761_1_101 (ec99905_6761_1_141 e ec99905_6761_1_34 (ec99905_6761_1_81 e) (ec99905_6761_1_134 e) (ec99905_6761_1_153 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_6761_1_145 e) (ec99905_6761_1_57 e) (ec99905_6761_1_57 e) ec99905_6761_1_60 ec99905_6761_1_60 (ec99905_6761_1_156 e) (ec99905_6761_1_156 e))

private theorem ec99905_6761_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_67 ec99905_6761_1_101) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_162 e (ec99905_6761_1_19 e (ec99905_6761_1_52 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6761_1_27 e) (ec99905_6761_1_27 e)) (ec99905_6761_1_81 e) (ec99905_6761_1_96 e) (ec99905_6761_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_6761_1_16 e) (ec99905_6761_1_27 e) (ec99905_6761_1_27 e) (ec99905_6761_1_57 e) (ec99905_6761_1_57 e) (ec99905_6761_1_58 e) (ec99905_6761_1_58 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_6761_1_8 e) (ec99905_6761_1_8 e)))

private theorem ec99905_6761_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_6761_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_146 e ec99905_6761_1_124 Bool.false (nat_lit 19) (ec99905_6761_1_163 e)

private theorem ec99905_6761_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) ec99905_6761_1_123 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_125 ec99905_6761_1_123) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_148 e ec99905_6761_1_125 ec99905_6761_1_123 Bool.false Bool.false (ec99905_6761_1_164 e)

private theorem ec99905_6761_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_111 ec99905_6761_1_91) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6761_1_160 e (ec99905_6761_1_146 e ec99905_6761_1_86 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_6761_1_145 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6761_1_89 e) (nat_lit 0) ec99905_6761_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_6761_1_145 e)) (ec99905_6761_1_150 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_6761_1_16 e) (ec99905_6761_1_63 e)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec99905_6761_1_59 e)) (ec99905_6761_1_16 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_6761_1_59 e)).1 (ec99905_6761_1_6 e ec_h0).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) (Nat.add ec99905_6761_1_37 ec99905_6761_1_49) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6761_1_63 e) (nat_lit 0) (ec99905_6761_1_15 ec99905_6761_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_6761_1_106 e)) (ec99905_6761_1_103 e ec99905_6761_1_0 (ec99905_6761_1_63 e) (ec99905_6761_1_40 e) (ec99905_6761_1_102 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_6761_1_106 e) ec99905_6761_1_37 ec99905_6761_1_49 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_6761_1_106 e) ec99905_6761_1_32 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_6761_1_106 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6761_1_27 e) (nat_lit 0) ec99905_6761_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_6761_1_106 e)) (ec99905_6761_1_107 e (nat_lit 1) (ec99905_6761_1_27 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec99905_6761_1_131 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6761_1_29 (ec99905_6761_1_27 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_6761_1_29 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_6761_1_29 ec99905_6761_1_14 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_6761_1_9))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_6761_1_9 (ec99905_6761_1_8 e) (ec99905_6761_1_6 e ec_h0).2.2.1).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_6761_1_106 e) (ec99905_6761_1_35 e) (ec99905_6761_1_63 e) ec99905_6761_1_33 ec99905_6761_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_6761_1_106 e) (ec99905_6761_1_27 e) ec99905_6761_1_22 (nat_lit 20) (ec99905_6761_1_103 e (nat_lit 1) (ec99905_6761_1_27 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec99905_6761_1_131 e))) (ec99905_6761_1_107 e ec99905_6761_1_0 (ec99905_6761_1_63 e) (ec99905_6761_1_40 e) (ec99905_6761_1_102 e)) (ec99905_6761_1_121 e)))))))

private theorem ec99905_6761_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_113 ec99905_6761_1_119) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_148 e ec99905_6761_1_113 ec99905_6761_1_119 Bool.false Bool.false (ec99905_6761_1_146 e ec99905_6761_1_110 Bool.false (nat_lit 4) (ec99905_6761_1_147 e (ec99905_6761_1_80 e) (ec99905_6761_1_75 e) ec99905_6761_1_54 ec99905_6761_1_73 (ec99905_6761_1_141 e ec99905_6761_1_2 (ec99905_6761_1_80 e) (ec99905_6761_1_112 e) (ec99905_6761_1_157 e)) (ec99905_6761_1_142 e ec99905_6761_1_36 (ec99905_6761_1_75 e) (ec99905_6761_1_135 e) (ec99905_6761_1_152 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_6761_1_43 e) (ec99905_6761_1_3 e)))) (ec99905_6761_1_146 e ec99905_6761_1_115 Bool.false (nat_lit 4) (ec99905_6761_1_149 e (ec99905_6761_1_95 e) (ec99905_6761_1_98 e) ec99905_6761_1_76 ec99905_6761_1_65 (ec99905_6761_1_141 e ec99905_6761_1_41 (ec99905_6761_1_95 e) (ec99905_6761_1_137 e) (ec99905_6761_1_151 e)) (ec99905_6761_1_142 e ec99905_6761_1_20 (ec99905_6761_1_98 e) (ec99905_6761_1_130 e) (ec99905_6761_1_154 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_6761_1_71 e) (ec99905_6761_1_3 e))))

private theorem ec99905_6761_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_117 ec99905_6761_1_105) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_148 e ec99905_6761_1_117 ec99905_6761_1_105 Bool.false Bool.false (ec99905_6761_1_146 e ec99905_6761_1_114 Bool.false (nat_lit 4) (ec99905_6761_1_147 e (ec99905_6761_1_89 e) (ec99905_6761_1_80 e) ec99905_6761_1_83 ec99905_6761_1_56 (ec99905_6761_1_141 e ec99905_6761_1_42 (ec99905_6761_1_89 e) (ec99905_6761_1_139 e) (ec99905_6761_1_144 e)) (ec99905_6761_1_142 e ec99905_6761_1_2 (ec99905_6761_1_80 e) (ec99905_6761_1_112 e) (ec99905_6761_1_157 e)) (ec99905_6761_1_19 e (ec99905_6761_1_53 e) (ec99905_6761_1_63 e) (ec99905_6761_1_80 e) (ec99905_6761_1_89 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_6761_1_38 e (ec99905_6761_1_53 e)) (ec99905_6761_1_80 e) (ec99905_6761_1_100 e) (ec99905_6761_1_17 e (ec99905_6761_1_53 e) (ec99905_6761_1_51 e) (ec99905_6761_1_82 e) (ec99905_6761_1_100 e) (ec99905_6761_1_26 e) (ec99905_6761_1_55 e) (ec99905_6761_1_39 e (ec99905_6761_1_82 e) (ec99905_6761_1_82 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_6761_1_82 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_6761_1_53 e) (ec99905_6761_1_16 e) (ec99905_6761_1_82 e) (ec99905_6761_1_51 e) (ec99905_6761_1_100 e) (ec99905_6761_1_55 e) (ec99905_6761_1_26 e) (ec99905_6761_1_23 e (ec99905_6761_1_82 e) ec99905_6761_1_14 (ec99905_6761_1_82 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_6761_1_82 e))))) (ec99905_6761_1_90 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_6761_1_7 (ec99905_6761_1_8 e))))) (ec99905_6761_1_161 e)

private theorem ec99905_6761_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) ec99905_6761_1_133 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_128 ec99905_6761_1_133) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_148 e ec99905_6761_1_128 ec99905_6761_1_133 Bool.false Bool.true (ec99905_6761_1_168 e)

private theorem ec99905_6761_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_122 ec99905_6761_1_126) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6761_1_148 e ec99905_6761_1_122 ec99905_6761_1_126 Bool.false Bool.true (ec99905_6761_1_146 e ec99905_6761_1_118 Bool.false (nat_lit 1) (ec99905_6761_1_147 e (ec99905_6761_1_62 e) (ec99905_6761_1_89 e) ec99905_6761_1_64 ec99905_6761_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_6761_1_145 e) (ec99905_6761_1_57 e) ec99905_6761_1_61 (nat_lit 20) (ec99905_6761_1_141 e ec99905_6761_1_12 (ec99905_6761_1_57 e) (ec99905_6761_1_127 e) (ec99905_6761_1_155 e))) (ec99905_6761_1_150 e) (ec99905_6761_1_19 e (ec99905_6761_1_63 e) (ec99905_6761_1_35 e) (ec99905_6761_1_89 e) (ec99905_6761_1_62 e) (ec99905_6761_1_90 e) (ec99905_6761_1_24 e (nat_lit 20) (ec99905_6761_1_27 e) (ec99905_6761_1_57 e) (ec99905_6761_1_58 e)) (ec99905_6761_1_121 e)))) (ec99905_6761_1_166 e ec_h0)

private theorem ec99905_6761_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_128 ec99905_6761_1_133) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6761_1_169 e (ec99905_6761_1_170 e ec_h0)

private theorem ec99905_6761_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LT.lt Nat instLTNat (ec99905_6761_1_92 e) (ec99905_6761_1_68 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LT.lt Nat instLTNat (ec99905_6761_1_92 e) (ec99905_6761_1_68 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) (Nat.add ec99905_6761_1_136 ec99905_6761_1_138) (ec99905_6761_1_148 e ec99905_6761_1_136 ec99905_6761_1_138 Bool.false Bool.true (ec99905_6761_1_148 e ec99905_6761_1_132 ec99905_6761_1_129 Bool.false Bool.false (ec99905_6761_1_165 e (ec99905_6761_1_146 e ec99905_6761_1_120 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_6761_1_145 e) (ec99905_6761_1_75 e) (ec99905_6761_1_95 e) ec99905_6761_1_72 ec99905_6761_1_77 (ec99905_6761_1_141 e ec99905_6761_1_36 (ec99905_6761_1_75 e) (ec99905_6761_1_135 e) (ec99905_6761_1_152 e)) (ec99905_6761_1_142 e ec99905_6761_1_41 (ec99905_6761_1_95 e) (ec99905_6761_1_137 e) (ec99905_6761_1_151 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt (ec99905_6761_1_92 e) (ec99905_6761_1_68 e) h)))) (ec99905_6761_1_167 e)) (ec99905_6761_1_171 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma degree_lt_edge_oai : e.setup.degree < e.edge := by
  change 4 * (Fintype.card e.B + Fintype.card e.B) * e.k < _
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Nat instLTNat (ec99905_6761_1_92 e) (ec99905_6761_1_68 e)) (ec99905_6761_1_172 e ec_h0)))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.degree_lt_edge_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.degree_lt_edge_oai
