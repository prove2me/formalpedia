-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:57.612685+00:00
-- url     : https://prove2.me/submissions/e51a4ff3-c13e-40ae-8638-a9886783914b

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
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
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
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_c9.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_48.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le
import Theorems.hex_f8.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_ce.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_eqComp
import Theorems.hex_56.hex_2f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_eqFlip
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_f4.hex_48.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revEq
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_ec.hex_55.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard
import Theorems.hex_1b.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale
import Theorems.hex_cc.hex_a0.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_card_tile
import Theorems.hex_27.hex_4a.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_10398_1_2126
import Theorems.hex_35.hex_9b.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_10398_1_2136
import Theorems.hex_74.hex_59.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_10398_1_2221
import Theorems.hex_5c.hex_d6.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_recipe_length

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
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section

section
variable (P : Prop) (a b : ℝ)

theorem revEq' (f : P → a = b) (x : a < b) (p : P) : False := x.ne (f p)
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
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

private theorem ec99905_2639_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) ec99905_2639_1_252 ec99905_2639_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2639_1_252) (Nat.mul n ec99905_2639_1_317) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_577 e m ec99905_2639_1_252 ec99905_2639_1_317

private theorem ec99905_2639_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_270 (ec99905_2639_1_564 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_270 (ec99905_2639_1_265 e) (ec99905_2639_1_564 e m) (ec99905_2639_1_571 e m)

private theorem ec99905_2639_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_248 (ec99905_2639_1_548 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_248 (ec99905_2639_1_240 e) (ec99905_2639_1_548 e m) (ec99905_2639_1_601 e m)

private theorem ec99905_2639_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_236 (ec99905_2639_1_544 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_236 ec99905_2639_1_232 (ec99905_2639_1_544 e m) (ec99905_2639_1_604 e m)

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

private theorem ec99905_2639_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) ec99905_2639_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279 ec99905_2639_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_572 e m ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245 (ec99905_2639_1_614 e m)

private theorem ec99905_2639_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_45 ec99905_2639_1_245 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245 (ec99905_2639_1_614 e m)

private theorem ec99905_2639_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2639_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_2639_1_252) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_315 ec99905_2639_1_325) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_576 e m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2639_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_2639_1_252) ec99905_2639_1_315 ec99905_2639_1_325 (ec99905_2639_1_573 e m ec99905_2639_1_25 ec99905_2639_1_301 (nat_lit 256) (ec99905_2639_1_570 e m ec99905_2639_1_0 ec99905_2639_1_25 ec99905_2639_1_170 (ec99905_2639_1_617 e m))) (ec99905_2639_1_587 e m (nat_lit 406) (ec99905_2639_1_616 e m))

private theorem ec99905_2639_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_315 ec99905_2639_1_325) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_634 e m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

/-! ## Rank losses -/

private theorem ec99905_8209_1_1563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_840 (ec99905_8209_1_1557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_819 (ec99905_8209_1_1552 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_819 (ec99905_8209_1_495 e) (ec99905_8209_1_1552 e) (ec99905_8209_1_1565 e)

private theorem ec99905_8209_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_809 (ec99905_8209_1_1551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_809 (ec99905_8209_1_673 e) (ec99905_8209_1_1551 e) (ec99905_8209_1_1603 e)

private theorem ec99905_8209_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_789 (ec99905_8209_1_1530 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_789 (ec99905_8209_1_694 e) (ec99905_8209_1_1530 e) (ec99905_8209_1_1613 e)

private theorem ec99905_8209_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_772 (ec99905_8209_1_1528 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_772 ec99905_8209_1_50 (ec99905_8209_1_1528 e) (ec99905_8209_1_1653 e)

private theorem ec99905_8209_1_1674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_772) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_772 ec99905_8209_1_50 (ec99905_8209_1_1528 e) (ec99905_8209_1_1653 e)

private theorem ec99905_8209_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_8209_1_50) (Nat.mul (nat_lit 1) ec99905_8209_1_1098) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1574 e ec99905_8209_1_50 ec99905_8209_1_1098 (nat_lit 1) (ec99905_8209_1_1674 e)

private theorem ec99905_8209_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_739 (ec99905_8209_1_1525 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_739 (ec99905_8209_1_489 e) (ec99905_8209_1_1525 e) (ec99905_8209_1_1673 e)

private theorem ec99905_8209_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_46 ec99905_8209_1_917 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) (Nat.add ec99905_8209_1_1105 ec99905_8209_1_917) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1571 e ec99905_8209_1_88 ec99905_8209_1_46 ec99905_8209_1_1105 ec99905_8209_1_917 (ec99905_8209_1_1682 e)

private theorem ec99905_8209_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_733 (ec99905_8209_1_1524 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_733 (ec99905_8209_1_152 e) (ec99905_8209_1_1524 e) (ec99905_8209_1_1696 e)

private theorem ec99905_8209_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_713 (ec99905_8209_1_1519 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_713 (ec99905_8209_1_575 e) (ec99905_8209_1_1519 e) (ec99905_8209_1_1713 e)

private theorem ec99905_8209_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_700 (ec99905_8209_1_1514 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_700 (ec99905_8209_1_650 e) (ec99905_8209_1_1514 e) (ec99905_8209_1_1729 e)

private theorem ec99905_8209_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_680 (ec99905_8209_1_1508 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_680 (ec99905_8209_1_1033 e) (ec99905_8209_1_1508 e) (ec99905_8209_1_1746 e)

private theorem ec99905_8209_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_667 (ec99905_8209_1_1503 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_667 (ec99905_8209_1_546 e) (ec99905_8209_1_1503 e) (ec99905_8209_1_1758 e)

private theorem ec99905_8209_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_652 (ec99905_8209_1_1500 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_652 (ec99905_8209_1_480 e) (ec99905_8209_1_1500 e) (ec99905_8209_1_1777 e)

private theorem ec99905_8209_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_647 (ec99905_8209_1_1497 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_647 (ec99905_8209_1_762 e) (ec99905_8209_1_1497 e) (ec99905_8209_1_1786 e)

private theorem ec99905_8209_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_631 (ec99905_8209_1_1492 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_631 (ec99905_8209_1_604 e) (ec99905_8209_1_1492 e) (ec99905_8209_1_1806 e)

private theorem ec99905_8209_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_602 (ec99905_8209_1_1482 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_602 (ec99905_8209_1_1157 e) (ec99905_8209_1_1482 e) (ec99905_8209_1_1819 e)

private theorem ec99905_8209_1_1851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_582 (ec99905_8209_1_1478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_582 (ec99905_8209_1_703 e) (ec99905_8209_1_1478 e) (ec99905_8209_1_1829 e)

private theorem ec99905_8209_1_1865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_551 (ec99905_8209_1_1477 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_551 ec99905_8209_1_49 (ec99905_8209_1_1477 e) (ec99905_8209_1_1851 e)

private theorem ec99905_8209_1_1878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_499 (ec99905_8209_1_1473 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_499 (ec99905_8209_1_683 e) (ec99905_8209_1_1473 e) (ec99905_8209_1_1865 e)

private theorem ec99905_8209_1_1891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_449 (ec99905_8209_1_1467 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_449 (ec99905_8209_1_803 e) (ec99905_8209_1_1467 e) (ec99905_8209_1_1878 e)

private theorem ec99905_8209_1_1898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_420 (ec99905_8209_1_1443 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_420 (ec99905_8209_1_1229 e) (ec99905_8209_1_1443 e) (ec99905_8209_1_1891 e)

private theorem ec99905_8209_1_1903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_384 (ec99905_8209_1_1349 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_384 (ec99905_8209_1_1333 e) (ec99905_8209_1_1349 e) (ec99905_8209_1_1898 e)

private theorem ec99905_8209_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_358 (ec99905_8209_1_1250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_358 (ec99905_8209_1_716 e) (ec99905_8209_1_1250 e) (ec99905_8209_1_1903 e)

private theorem ec99905_8209_1_1921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_320 (ec99905_8209_1_1133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_320 (ec99905_8209_1_737 e) (ec99905_8209_1_1133 e) (ec99905_8209_1_1910 e)

private theorem ec99905_8209_1_1927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_257) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_257 ec99905_8209_1_46 (ec99905_8209_1_1081 e) (ec99905_8209_1_1921 e)

private theorem ec99905_8209_1_1928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_257 (ec99905_8209_1_1081 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_257 ec99905_8209_1_46 (ec99905_8209_1_1081 e) (ec99905_8209_1_1921 e)

private theorem ec99905_8209_1_1937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_220) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_220 ec99905_8209_1_48 (ec99905_8209_1_1005 e) (ec99905_8209_1_1928 e)

private theorem ec99905_8209_1_1946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) ec99905_8209_1_1247 → @Eq Real ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_902 ec99905_8209_1_1247) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) ec99905_8209_1_902 ec99905_8209_1_1247 (ec99905_8209_1_1937 e)

private theorem ec99905_8209_1_2005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) (Nat.add ec99905_8209_1_1105 ec99905_8209_1_917) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1702 e (ec99905_8209_1_1927 e)

private theorem ec99905_8209_1_2090 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_902 ec99905_8209_1_1247) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1946 e (ec99905_8209_1_2005 e)

private theorem ec99905_8209_1_2091 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_902 ec99905_8209_1_1247) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2090 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

private theorem ec99905_10398_1_35 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_10398_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_35 e ec_h0).1

private theorem ec99905_10398_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_35 e ec_h0).2

private theorem ec99905_10398_1_48 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec99905_10398_1_49 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_44 e ec_h0).2.2

private theorem ec99905_10398_1_60 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec99905_10398_1_48 (nat_lit 0)

private theorem ec99905_10398_1_99 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec99905_10398_1_69

private theorem ec99905_10398_1_103 :
    @Eq Real ec99905_10398_1_86 ec99905_10398_1_86 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_10398_1_86

private theorem ec99905_10398_1_106 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec99905_10398_1_69

private theorem ec99905_10398_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec99905_10398_1_69

private theorem ec99905_10398_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s ec99905_10398_1_69 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec99905_10398_1_69

private theorem ec99905_10398_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (@LT.lt Real Real.instLT (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_10398_1_88 e)

private theorem ec99905_10398_1_133 :
    ∀ (y : Real), @LE.le Real Real.instLE ec99905_10398_1_86 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec99905_10398_1_86 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_10398_1_86

private theorem ec99905_10398_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_10398_1_88 e)

private theorem ec99905_10398_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_178 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_10398_1_109 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_184 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_143 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_10398_1_143 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_209 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_10398_1_146 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_10398_1_146 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_10398_1_146

private theorem ec99905_10398_1_216 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_217 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_10398_1_109 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_224 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s ec99905_10398_1_109 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_10398_1_56 (ec99905_10398_1_61 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec99905_10398_1_56) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_10398_1_56 (ec99905_10398_1_61 e)

private theorem ec99905_10398_1_295 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_156 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_10398_1_156 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec99905_10398_1_296 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_10398_1_304 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_10398_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_10398_1_71 (ec99905_10398_1_61 e) (ec99905_10398_1_49 e ec_h0).1

private theorem ec99905_10398_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_367 e ec_h0).2

private theorem ec99905_10398_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_145 e ec99905_10398_1_81 ((by decide +kernel))).2

private theorem ec99905_10398_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_145 e ec99905_10398_1_62 ((by decide +kernel))).2

private theorem ec99905_10398_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_370 e).2.1

private theorem ec99905_10398_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_369 e).2.1

private theorem ec99905_10398_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_10398_1_143 e) ec99905_10398_1_72 ((by decide +kernel))).2

private theorem ec99905_10398_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_390 e).2.1

private theorem ec99905_10398_1_414 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10398_1_392)) ec99905_10398_1_392) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_10398_1_392

private theorem ec99905_10398_1_417 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10398_1_392)) ec99905_10398_1_392 :=
  ec99905_10398_1_414.2

private theorem ec99905_10398_1_418 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392) :=
  ec99905_10398_1_414.1

private theorem ec99905_10398_1_436 :
    @Eq Real ec99905_10398_1_172 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_10398_1_172 ec99905_10398_1_86 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_10398_1_71)

private theorem ec99905_10398_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_10398_1_377 e) ec99905_10398_1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_10398_1_377 e)) (@Nat.cast Real Real.instNatCast ec99905_10398_1_52)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_10398_1_377 e) ec99905_10398_1_52

private theorem ec99905_10398_1_468 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_159) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_10398_1_159 ec99905_10398_1_86 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_10398_1_52)

private theorem ec99905_10398_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_10398_1_464 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10398_1_464 e))) (ec99905_10398_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_10398_1_464 e)

private theorem ec99905_10398_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10398_1_464 e))) (ec99905_10398_1_464 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_472 e).2

private theorem ec99905_10398_1_506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_10398_1_169 (ec99905_10398_1_143 e)) (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10398_1_169 (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_10398_1_56)

private theorem ec99905_10398_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_481 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_10398_1_481 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_544 e)

private theorem ec99905_10398_1_565 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_10398_1_392 ec99905_10398_1_86 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec99905_10398_1_566 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_10398_1_396 ec99905_10398_1_86 Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5))

private theorem ec99905_10398_1_568 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 ec99905_10398_1_55 ec99905_10398_1_471 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

private theorem ec99905_10398_1_580 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

private theorem ec99905_10398_1_583 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

private theorem ec99905_10398_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)

private theorem ec99905_10398_1_596 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_10398_1_172 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_436

private theorem ec99905_10398_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_604 e) (ec99905_10398_1_604 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_604 e)

private theorem ec99905_10398_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_645 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_10398_1_645 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_10398_1_645 e)

private theorem ec99905_10398_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_659 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_659 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_659 e)

private theorem ec99905_10398_1_674 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_69 d) :=
  ec99905_10398_1_112 ec99905_10398_1_616

private theorem ec99905_10398_1_677 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 ec99905_10398_1_69 ec99905_10398_1_616 :=
  ec99905_10398_1_121 ec99905_10398_1_616

private theorem ec99905_10398_1_679 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_69 d) :=
  ec99905_10398_1_106 ec99905_10398_1_616

private theorem ec99905_10398_1_694 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642

private theorem ec99905_10398_1_696 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642

private theorem ec99905_10398_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 ec99905_10398_1_74 ec99905_10398_1_642 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642

private theorem ec99905_10398_1_700 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10398_1_695 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10398_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_10398_1_695

private theorem ec99905_10398_1_704 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10398_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10398_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_10398_1_695

private theorem ec99905_10398_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) ec99905_10398_1_109 (ec99905_10398_1_651 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_651 e)

private theorem ec99905_10398_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_651 e)

private theorem ec99905_10398_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_651 e)

private theorem ec99905_10398_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_651 e)

private theorem ec99905_10398_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_741 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_741 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_741 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_741 e)

private theorem ec99905_10398_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LE.le Real Real.instLE (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)

private theorem ec99905_10398_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_88 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_410 (ec99905_10398_1_88 e) ec99905_10398_1_418 (ec99905_10398_1_43 e ec_h0)

private theorem ec99905_10398_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_10398_1_410 (ec99905_10398_1_88 e) (ec99905_10398_1_43 e ec_h0) ec99905_10398_1_418

private theorem ec99905_10398_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_592 e) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_592 e) ec99905_10398_1_396) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_592 e) ec99905_10398_1_396

private theorem ec99905_10398_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_756 e) (ec99905_10398_1_756 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_756 e)

private theorem ec99905_10398_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_112 (ec99905_10398_1_734 e)

private theorem ec99905_10398_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) ec99905_10398_1_69 (ec99905_10398_1_734 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_121 (ec99905_10398_1_734 e)

private theorem ec99905_10398_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_106 (ec99905_10398_1_734 e)

private theorem ec99905_10398_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)

private theorem ec99905_10398_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)

private theorem ec99905_10398_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)

private theorem ec99905_10398_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) ec99905_10398_1_115 (ec99905_10398_1_766 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)

private theorem ec99905_10398_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_466 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_91 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_10398_1_466 e) (ec99905_10398_1_91 e) (ec99905_10398_1_44 e ec_h0).1 (ec99905_10398_1_472 e).1

private theorem ec99905_10398_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_10398_1_452 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 6) (ec99905_10398_1_143 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_10398_1_452 e) (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 0) (ec99905_10398_1_506 e)

private theorem ec99905_10398_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_835 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_835 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_835 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_835 e)

private theorem ec99905_10398_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_835 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_835 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_835 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_835 e)

private theorem ec99905_10398_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)

private theorem ec99905_10398_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) ec99905_10398_1_129 (ec99905_10398_1_790 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)

private theorem ec99905_10398_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_129 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)

private theorem ec99905_10398_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_129 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)

private theorem ec99905_10398_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) ec99905_10398_1_131 (ec99905_10398_1_807 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)

private theorem ec99905_10398_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)

private theorem ec99905_10398_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_131 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)

private theorem ec99905_10398_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_118 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)

private theorem ec99905_10398_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_868 e) (ec99905_10398_1_868 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_868 e)

private theorem ec99905_10398_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_131 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)

private theorem ec99905_10398_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_118 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)

private theorem ec99905_10398_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) ec99905_10398_1_118 (ec99905_10398_1_808 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)

private theorem ec99905_10398_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)

private theorem ec99905_10398_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_873 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_873 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_873 e)

private theorem ec99905_10398_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_890 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_890 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_890 e)

private theorem ec99905_10398_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 (ec99905_10398_1_143 e) ec99905_10398_1_596 (ec99905_10398_1_367 e ec_h0).1

private theorem ec99905_10398_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_748 e) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_748 e) ec99905_10398_1_396) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_748 e) ec99905_10398_1_396

private theorem ec99905_10398_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_369 e).1 (ec99905_10398_1_771 e ec_h0)

private theorem ec99905_10398_1_916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_370 e).1 (ec99905_10398_1_771 e ec_h0)

private theorem ec99905_10398_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_10398_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) (ec99905_10398_1_88 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_10398_1_592 e) (ec99905_10398_1_88 e) Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10398_1_396 (ec99905_10398_1_88 e) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))

private theorem ec99905_10398_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_464 e) (ec99905_10398_1_512 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_10398_1_512 e) (ec99905_10398_1_464 e) (ec99905_10398_1_475 e)

private theorem ec99905_10398_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_952 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_952 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_952 e)

private theorem ec99905_10398_1_955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_10398_1_952 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_952 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_952 e)

private theorem ec99905_10398_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_983 e) (ec99905_10398_1_983 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_983 e)

private theorem ec99905_10398_1_990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) ec99905_10398_1_109 (ec99905_10398_1_942 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_998 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 ec99905_10398_1_36 ec99905_10398_1_248 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248 ec99905_10398_1_568

private theorem ec99905_10398_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) ec99905_10398_1_109 (ec99905_10398_1_957 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_120 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)

private theorem ec99905_10398_1_1003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_120 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)

private theorem ec99905_10398_1_1004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) ec99905_10398_1_120 (ec99905_10398_1_961 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)

private theorem ec99905_10398_1_1006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)

private theorem ec99905_10398_1_1008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1000 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1000 e)

private theorem ec99905_10398_1_1011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1000 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1000 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1000 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1000 e)

private theorem ec99905_10398_1_1015 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) ec99905_10398_1_57 (ec99905_10398_1_987 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)

private theorem ec99905_10398_1_1016 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_57 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)

private theorem ec99905_10398_1_1017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_1013 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_10398_1_1013 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_10398_1_1013 e)

private theorem ec99905_10398_1_1018 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_57 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)

private theorem ec99905_10398_1_1022 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec99905_10398_1_1013 e)) (ec99905_10398_1_1013 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_10398_1_1013 e)

private theorem ec99905_10398_1_1026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_133 (ec99905_10398_1_143 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_61 e)).2 (ec99905_10398_1_908 e ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_10398_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_10398_1_143 e) (ec99905_10398_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_10398_1_61 e) (ec99905_10398_1_23 e) (ec99905_10398_1_49 e ec_h0).2) (ec99905_10398_1_908 e ec_h0)

private theorem ec99905_10398_1_1047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_1024 e)

private theorem ec99905_10398_1_1048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_1024 e)

private theorem ec99905_10398_1_1049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_1024 e)

private theorem ec99905_10398_1_1050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) ec99905_10398_1_109 (ec99905_10398_1_1024 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_1024 e)

private theorem ec99905_10398_1_1053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1046 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1046 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1046 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1046 e)

private theorem ec99905_10398_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1046 e)

private theorem ec99905_10398_1_1072 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (b : Real), (@LE.le Real Real.instLE (ec99905_10398_1_1068 e) b → False) → @LT.lt Real Real.instLT b (ec99905_10398_1_1068 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_10398_1_1068 e)

private theorem ec99905_10398_1_1078 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_215 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)

private theorem ec99905_10398_1_1079 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) ec99905_10398_1_215 (ec99905_10398_1_1057 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)

private theorem ec99905_10398_1_1080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_215 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)

private theorem ec99905_10398_1_1081 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)

private theorem ec99905_10398_1_1084 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1085 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1087 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1091 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1093 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1094 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1095 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_10398_1_1068 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_10398_1_1068 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_1068 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 6) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_60 (nat_lit 6) (ec99905_10398_1_1068 e)

private theorem ec99905_10398_1_1103 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 ec99905_10398_1_9 ec99905_10398_1_266 :=
  ec99905_10398_1_99 ec99905_10398_1_616 ec99905_10398_1_9 ec99905_10398_1_396 ec99905_10398_1_266 ec99905_10398_1_677

private theorem ec99905_10398_1_1106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_205 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)

private theorem ec99905_10398_1_1107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)

private theorem ec99905_10398_1_1109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_205 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)

private theorem ec99905_10398_1_1110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) ec99905_10398_1_205 (ec99905_10398_1_1066 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)

private theorem ec99905_10398_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1104 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1104 e)

private theorem ec99905_10398_1_1112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1104 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1104 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1104 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1104 e)

private theorem ec99905_10398_1_1120 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 ec99905_10398_1_39 ec99905_10398_1_245 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 ec99905_10398_1_39 ec99905_10398_1_429 ec99905_10398_1_245 ec99905_10398_1_697

private theorem ec99905_10398_1_1122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_10398_1_748 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 7) (ec99905_10398_1_440 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_10398_1_748 e) (ec99905_10398_1_440 e) Bool.false (nat_lit 7) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10398_1_393 (ec99905_10398_1_440 e) Bool.false (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 7)))

private theorem ec99905_10398_1_1148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) ec99905_10398_1_63 ec99905_10398_1_469 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_739 e ec99905_10398_1_63 (ec99905_10398_1_143 e) ec99905_10398_1_469 (ec99905_10398_1_735 e)

private theorem ec99905_10398_1_1152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_1126 e)

private theorem ec99905_10398_1_1153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) ec99905_10398_1_109 (ec99905_10398_1_1126 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_1126 e)

private theorem ec99905_10398_1_1156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_1126 e)

private theorem ec99905_10398_1_1158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_1126 e)

private theorem ec99905_10398_1_1159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1157 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1157 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1157 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1157 e)

private theorem ec99905_10398_1_1160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1157 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1157 e)

private theorem ec99905_10398_1_1162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_1063 e) (ec99905_10398_1_544 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1063 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_10398_1_1063 e) (ec99905_10398_1_544 e)).2.2.1

private theorem ec99905_10398_1_1179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_1176 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_1176 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_1176 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_1176 e)

private theorem ec99905_10398_1_1216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) ec99905_10398_1_9 (ec99905_10398_1_636 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_99 (ec99905_10398_1_734 e) ec99905_10398_1_9 (ec99905_10398_1_88 e) (ec99905_10398_1_636 e) (ec99905_10398_1_797 e)

private theorem ec99905_10398_1_1223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_1187 e) ec99905_10398_1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1187 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_1187 e) → @LE.le Real Real.instLE (ec99905_10398_1_1187 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_1187 e) ec99905_10398_1_52) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_10398_1_1187 e) ec99905_10398_1_52 ((by decide +kernel))).2.2

private theorem ec99905_10398_1_1224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_1187 e) ec99905_10398_1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1187 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_1223 e).1

private theorem ec99905_10398_1_1243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) ec99905_10398_1_57 (ec99905_10398_1_627 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_834 e ec99905_10398_1_57 ec99905_10398_1_159 (ec99905_10398_1_627 e) (ec99905_10398_1_836 e)

private theorem ec99905_10398_1_1244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_1227 e)

private theorem ec99905_10398_1_1245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_1227 e)

private theorem ec99905_10398_1_1246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_1227 e)

private theorem ec99905_10398_1_1247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) ec99905_10398_1_109 (ec99905_10398_1_1227 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_1227 e)

private theorem ec99905_10398_1_1248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_594 e).1 (ec99905_10398_1_908 e ec_h0) (ec99905_10398_1_915 e ec_h0)

private theorem ec99905_10398_1_1250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1242 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1242 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1242 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1242 e)

private theorem ec99905_10398_1_1251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1242 e)

private theorem ec99905_10398_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) ec99905_10398_1_73 (ec99905_10398_1_646 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_855 e ec99905_10398_1_73 (ec99905_10398_1_143 e) (ec99905_10398_1_646 e) (ec99905_10398_1_859 e)

private theorem ec99905_10398_1_1260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)

private theorem ec99905_10398_1_1264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) ec99905_10398_1_51 (ec99905_10398_1_663 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_875 e ec99905_10398_1_51 (ec99905_10398_1_137 e) (ec99905_10398_1_663 e) (ec99905_10398_1_874 e)

private theorem ec99905_10398_1_1265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) ec99905_10398_1_78 (ec99905_10398_1_671 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_893 e ec99905_10398_1_78 (ec99905_10398_1_137 e) (ec99905_10398_1_671 e) (ec99905_10398_1_887 e)

private theorem ec99905_10398_1_1267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_359 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)

private theorem ec99905_10398_1_1269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_359 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)

private theorem ec99905_10398_1_1270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)

private theorem ec99905_10398_1_1271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_359 (ec99905_10398_1_1249 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)

private theorem ec99905_10398_1_1273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10398_1_1268 e))) (ec99905_10398_1_1268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_10398_1_1268 e)).2

private theorem ec99905_10398_1_1285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_102 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)

private theorem ec99905_10398_1_1287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) ec99905_10398_1_102 (ec99905_10398_1_1258 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)

private theorem ec99905_10398_1_1288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)

private theorem ec99905_10398_1_1289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_102 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)

private theorem ec99905_10398_1_1290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1283 e)

private theorem ec99905_10398_1_1291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1283 e)

private theorem ec99905_10398_1_1292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1283 e)

private theorem ec99905_10398_1_1294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1283 e)

private theorem ec99905_10398_1_1311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) ec99905_10398_1_19 ec99905_10398_1_278 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_739 e ec99905_10398_1_19 ec99905_10398_1_172 ec99905_10398_1_278 (ec99905_10398_1_1148 e)

private theorem ec99905_10398_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_594 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_10398_1_1248 e ec_h0)

private theorem ec99905_10398_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) ec99905_10398_1_63 (ec99905_10398_1_827 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_996 e ec99905_10398_1_63 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e) (ec99905_10398_1_993 e)

private theorem ec99905_10398_1_1325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) ec99905_10398_1_63 (ec99905_10398_1_851 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1009 e ec99905_10398_1_63 ec99905_10398_1_159 (ec99905_10398_1_851 e) (ec99905_10398_1_999 e)

private theorem ec99905_10398_1_1326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) ec99905_10398_1_58 (ec99905_10398_1_853 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1006 e ec99905_10398_1_58 ec99905_10398_1_159 (ec99905_10398_1_853 e) (ec99905_10398_1_1005 e)

private theorem ec99905_10398_1_1340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) ec99905_10398_1_2 (ec99905_10398_1_542 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) ec99905_10398_1_2 (ec99905_10398_1_748 e) (ec99905_10398_1_542 e) (ec99905_10398_1_1015 e)

private theorem ec99905_10398_1_1343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_10398_1_146 (ec99905_10398_1_137 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_209 ec99905_10398_1_433 (ec99905_10398_1_137 e) (ec99905_10398_1_209 ec99905_10398_1_392 ec99905_10398_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_10398_1_392 ec99905_10398_1_146 ec99905_10398_1_565) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_10398_1_433 ec99905_10398_1_392 ec99905_10398_1_417)) (ec99905_10398_1_773 e ec_h0)

private theorem ec99905_10398_1_1344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) ec99905_10398_1_2 ec99905_10398_1_263 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_834 e ec99905_10398_1_2 (ec99905_10398_1_412 e) ec99905_10398_1_263 (ec99905_10398_1_1243 e)

private theorem ec99905_10398_1_1348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) ec99905_10398_1_34 ec99905_10398_1_252 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_855 e ec99905_10398_1_34 (ec99905_10398_1_452 e) ec99905_10398_1_252 (ec99905_10398_1_1256 e)

private theorem ec99905_10398_1_1366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) ec99905_10398_1_63 (ec99905_10398_1_684 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1047 e ec99905_10398_1_63 (ec99905_10398_1_659 e) (ec99905_10398_1_684 e) (ec99905_10398_1_1050 e)

private theorem ec99905_10398_1_1368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) ec99905_10398_1_14 ec99905_10398_1_289 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_875 e ec99905_10398_1_14 (ec99905_10398_1_502 e) ec99905_10398_1_289 (ec99905_10398_1_1264 e)

private theorem ec99905_10398_1_1369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) ec99905_10398_1_15 ec99905_10398_1_257 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_893 e ec99905_10398_1_15 (ec99905_10398_1_491 e) ec99905_10398_1_257 (ec99905_10398_1_1265 e)

private theorem ec99905_10398_1_1393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) ec99905_10398_1_124 ec99905_10398_1_774 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1081 e ec99905_10398_1_124 (ec99905_10398_1_655 e) ec99905_10398_1_774 (ec99905_10398_1_1079 e)

private theorem ec99905_10398_1_1396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)

private theorem ec99905_10398_1_1398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) ec99905_10398_1_105 (ec99905_10398_1_1394 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)

private theorem ec99905_10398_1_1400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)

private theorem ec99905_10398_1_1401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_115 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_832 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10398_1_1344 e)

private theorem ec99905_10398_1_1402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)

private theorem ec99905_10398_1_1404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1397 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1397 e)

private theorem ec99905_10398_1_1405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1397 e)

private theorem ec99905_10398_1_1407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) ec99905_10398_1_97 (ec99905_10398_1_820 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1107 e ec99905_10398_1_97 (ec99905_10398_1_655 e) (ec99905_10398_1_820 e) (ec99905_10398_1_1110 e)

private theorem ec99905_10398_1_1410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) ec99905_10398_1_86 ec99905_10398_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_86) (Nat.mul n ec99905_10398_1_183) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_1397 e) ec99905_10398_1_86 ec99905_10398_1_183

private theorem ec99905_10398_1_1412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_111 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)

private theorem ec99905_10398_1_1413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_111 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)

private theorem ec99905_10398_1_1414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)

private theorem ec99905_10398_1_1416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) ec99905_10398_1_111 (ec99905_10398_1_1408 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)

private theorem ec99905_10398_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1415 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1415 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_1415 e)

private theorem ec99905_10398_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) ec99905_10398_1_19 (ec99905_10398_1_579 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_996 e ec99905_10398_1_19 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e) (ec99905_10398_1_1321 e)

private theorem ec99905_10398_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) ec99905_10398_1_19 (ec99905_10398_1_639 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1009 e ec99905_10398_1_19 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e) (ec99905_10398_1_1325 e)

private theorem ec99905_10398_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) ec99905_10398_1_109 (ec99905_10398_1_1423 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_1423 e)

private theorem ec99905_10398_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) ec99905_10398_1_28 (ec99905_10398_1_631 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1006 e ec99905_10398_1_28 (ec99905_10398_1_412 e) (ec99905_10398_1_631 e) (ec99905_10398_1_1326 e)

private theorem ec99905_10398_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_1423 e)

private theorem ec99905_10398_1_1430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_1423 e)

private theorem ec99905_10398_1_1431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_1423 e)

private theorem ec99905_10398_1_1433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)) (ec99905_10398_1_412 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_120 ec99905_10398_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1003 e ec99905_10398_1_28 (ec99905_10398_1_412 e) (ec99905_10398_1_631 e) (ec99905_10398_1_1326 e)

private theorem ec99905_10398_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1432 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1432 e)

private theorem ec99905_10398_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1432 e)

private theorem ec99905_10398_1_1436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) ec99905_10398_1_63 (ec99905_10398_1_839 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1156 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_839 e) (ec99905_10398_1_1153 e)

private theorem ec99905_10398_1_1441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) ec99905_10398_1_19 (ec99905_10398_1_562 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1047 e ec99905_10398_1_19 (ec99905_10398_1_143 e) (ec99905_10398_1_562 e) (ec99905_10398_1_1366 e)

private theorem ec99905_10398_1_1442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1184 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1182 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10398_1_1184 e) (ec99905_10398_1_1182 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_10398_1_1060 e) (ec99905_10398_1_544 e))

private theorem ec99905_10398_1_1450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) ec99905_10398_1_66 ec99905_10398_1_467 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1081 e ec99905_10398_1_66 ec99905_10398_1_429 ec99905_10398_1_467 (ec99905_10398_1_1393 e)

private theorem ec99905_10398_1_1454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) ec99905_10398_1_63 (ec99905_10398_1_967 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1246 e ec99905_10398_1_63 (ec99905_10398_1_952 e) (ec99905_10398_1_967 e) (ec99905_10398_1_1247 e)

private theorem ec99905_10398_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) ec99905_10398_1_80 (ec99905_10398_1_505 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1107 e ec99905_10398_1_80 (ec99905_10398_1_502 e) (ec99905_10398_1_505 e) (ec99905_10398_1_1407 e)

private theorem ec99905_10398_1_1459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_322 (ec99905_10398_1_1183 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_322 ec99905_10398_1_159 (ec99905_10398_1_1183 e) (ec99905_10398_1_1271 e)

private theorem ec99905_10398_1_1462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) ec99905_10398_1_64 ec99905_10398_1_470 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1288 e ec99905_10398_1_64 (ec99905_10398_1_1192 e) ec99905_10398_1_470 (ec99905_10398_1_1287 e)

private theorem ec99905_10398_1_1467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) ec99905_10398_1_19 (ec99905_10398_1_629 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1156 e ec99905_10398_1_19 ec99905_10398_1_396 (ec99905_10398_1_629 e) (ec99905_10398_1_1436 e)

private theorem ec99905_10398_1_1470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) ec99905_10398_1_8 ec99905_10398_1_293 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1081 e ec99905_10398_1_8 ec99905_10398_1_156 ec99905_10398_1_293 (ec99905_10398_1_1450 e)

private theorem ec99905_10398_1_1473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) ec99905_10398_1_21 ec99905_10398_1_276 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1107 e ec99905_10398_1_21 (ec99905_10398_1_233 e) ec99905_10398_1_276 (ec99905_10398_1_1456 e)

private theorem ec99905_10398_1_1484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_215 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1080 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec99905_10398_1_1470 e)

private theorem ec99905_10398_1_1485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) ec99905_10398_1_19 ec99905_10398_1_473 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1246 e ec99905_10398_1_19 (ec99905_10398_1_748 e) ec99905_10398_1_473 (ec99905_10398_1_1454 e)

private theorem ec99905_10398_1_1488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) ec99905_10398_1_12 ec99905_10398_1_264 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1288 e ec99905_10398_1_12 ec99905_10398_1_156 ec99905_10398_1_264 (ec99905_10398_1_1462 e)

private theorem ec99905_10398_1_1496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_270 (ec99905_10398_1_1096 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_270 (ec99905_10398_1_412 e) (ec99905_10398_1_1096 e) (ec99905_10398_1_1459 e)

private theorem ec99905_10398_1_1500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) ec99905_10398_1_53 (ec99905_10398_1_1235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1402 e ec99905_10398_1_53 (ec99905_10398_1_1200 e) (ec99905_10398_1_1235 e) (ec99905_10398_1_1398 e)

private theorem ec99905_10398_1_1504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) ec99905_10398_1_54 (ec99905_10398_1_1263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1414 e ec99905_10398_1_54 (ec99905_10398_1_1200 e) (ec99905_10398_1_1263 e) (ec99905_10398_1_1416 e)

private theorem ec99905_10398_1_1506 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_396 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 (Nat.add ec99905_10398_1_297 ec99905_10398_1_407) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_396 (nat_lit 0) ec99905_10398_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99905_10398_1_676) (ec99905_10398_1_674 ec99905_10398_1_9 ec99905_10398_1_396 ec99905_10398_1_266 ec99905_10398_1_677) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_10398_1_676 ec99905_10398_1_297 ec99905_10398_1_407 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_10398_1_676 ec99905_10398_1_200 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_10398_1_676 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99905_10398_1_676) (ec99905_10398_1_679 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec99905_10398_1_1103) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99905_10398_1_676 ec99905_10398_1_147 ec99905_10398_1_396 ec99905_10398_1_223 ec99905_10398_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_10398_1_676 ec99905_10398_1_86 ec99905_10398_1_107 (nat_lit 5) (ec99905_10398_1_674 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec99905_10398_1_1103)) (ec99905_10398_1_679 ec99905_10398_1_9 ec99905_10398_1_396 ec99905_10398_1_266 ec99905_10398_1_677) ec99905_10398_1_566))

private theorem ec99905_10398_1_1507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) ec99905_10398_1_63 (ec99905_10398_1_1392 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1429 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_1392 e) (ec99905_10398_1_1427 e)

private theorem ec99905_10398_1_1508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_179 (ec99905_10398_1_1035 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_179 (ec99905_10398_1_143 e) (ec99905_10398_1_1035 e) (ec99905_10398_1_1496 e)

private theorem ec99905_10398_1_1522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_669 (ec99905_10398_1_1517 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_233 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e (ec99905_10398_1_233 e)

private theorem ec99905_10398_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)

private theorem ec99905_10398_1_1540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)

private theorem ec99905_10398_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_665 (ec99905_10398_1_1520 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)

private theorem ec99905_10398_1_1542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)

private theorem ec99905_10398_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_429 ec99905_10398_1_702 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_429) (Nat.mul n ec99905_10398_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1530 e ec99905_10398_1_429 ec99905_10398_1_702

private theorem ec99905_10398_1_1555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_429 ec99905_10398_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_429) (Nat.mul n ec99905_10398_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e ec99905_10398_1_429 ec99905_10398_1_699

private theorem ec99905_10398_1_1556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_128 (ec99905_10398_1_968 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_128 ec99905_10398_1_172 (ec99905_10398_1_968 e) (ec99905_10398_1_1508 e)

private theorem ec99905_10398_1_1557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) ec99905_10398_1_13 ec99905_10398_1_290 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1402 e ec99905_10398_1_13 (ec99905_10398_1_1192 e) ec99905_10398_1_290 (ec99905_10398_1_1500 e)

private theorem ec99905_10398_1_1560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) ec99905_10398_1_0 ec99905_10398_1_240 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1414 e ec99905_10398_1_0 (ec99905_10398_1_1241 e) ec99905_10398_1_240 (ec99905_10398_1_1504 e)

private theorem ec99905_10398_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_79 (ec99905_10398_1_650 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_79 (ec99905_10398_1_591 e) (ec99905_10398_1_650 e) (ec99905_10398_1_1556 e)

private theorem ec99905_10398_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_654 (ec99905_10398_1_1563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_105 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1400 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553862148)) (ec99905_10398_1_1557 e)

private theorem ec99905_10398_1_1581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_643 e) ec99905_10398_1_959 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec99905_10398_1_643 e)) (Nat.mul n ec99905_10398_1_959) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_643 e) ec99905_10398_1_959

private theorem ec99905_10398_1_1582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) ec99905_10398_1_19 (ec99905_10398_1_1297 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1429 e ec99905_10398_1_19 (ec99905_10398_1_1118 e) (ec99905_10398_1_1297 e) (ec99905_10398_1_1507 e)

private theorem ec99905_10398_1_1585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1192 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1185 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10398_1_1192 e) (ec99905_10398_1_1185 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec99905_10398_1_1192 e) (ec99905_10398_1_1188 e) (ec99905_10398_1_1185 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_10398_1_1188 e) (ec99905_10398_1_1192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_10398_1_1192 e) (ec99905_10398_1_1188 e) (ec99905_10398_1_1442 e))) (ec99905_10398_1_1162 e))

private theorem ec99905_10398_1_1587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)) (ec99905_10398_1_452 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_359 ec99905_10398_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1269 e ec99905_10398_1_24 (ec99905_10398_1_452 e) ec99905_10398_1_249 (ec99905_10398_1_1564 e)

private theorem ec99905_10398_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_24 ec99905_10398_1_249 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_24 (ec99905_10398_1_452 e) ec99905_10398_1_249 (ec99905_10398_1_1564 e)

private theorem ec99905_10398_1_1589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_359 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1269 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92)) (ec99905_10398_1_1588 e)

private theorem ec99905_10398_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_464 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_171 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_60 (nat_lit 0) (ec99905_10398_1_464 e) (ec99905_10398_1_171 e) (ec99905_10398_1_916 e ec_h0) (ec99905_10398_1_178 (ec99905_10398_1_942 e) (Nat.add ec99905_10398_1_432 ec99905_10398_1_437) (ec99905_10398_1_464 e) (ec99905_10398_1_171 e) ec99905_10398_1_242 ec99905_10398_1_316 (ec99905_10398_1_990 e ec99905_10398_1_19 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e) (ec99905_10398_1_1321 e)) (ec99905_10398_1_992 e ec99905_10398_1_63 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e) (ec99905_10398_1_993 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_994 e) ec99905_10398_1_432 ec99905_10398_1_437 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_994 e) (ec99905_10398_1_464 e) (ec99905_10398_1_512 e) ec99905_10398_1_236 ec99905_10398_1_204 (ec99905_10398_1_992 e ec99905_10398_1_19 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e) (ec99905_10398_1_1321 e)) (ec99905_10398_1_990 e (nat_lit 1) (ec99905_10398_1_512 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1422 e)) (ec99905_10398_1_475 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_994 e) (ec99905_10398_1_512 e) (ec99905_10398_1_171 e) ec99905_10398_1_211 ec99905_10398_1_331 (ec99905_10398_1_992 e (nat_lit 1) (ec99905_10398_1_512 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1422 e)) (ec99905_10398_1_990 e ec99905_10398_1_63 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e) (ec99905_10398_1_993 e)) (ec99905_10398_1_837 e ec_h0))))

private theorem ec99905_10398_1_1608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_653) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_653 (ec99905_10398_1_137 e) (ec99905_10398_1_1512 e) (ec99905_10398_1_1526 e)

private theorem ec99905_10398_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_653 (ec99905_10398_1_1512 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_653 (ec99905_10398_1_137 e) (ec99905_10398_1_1512 e) (ec99905_10398_1_1526 e)

private theorem ec99905_10398_1_1610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_649) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_649 (ec99905_10398_1_137 e) (ec99905_10398_1_1515 e) (ec99905_10398_1_1541 e)

private theorem ec99905_10398_1_1611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_649 (ec99905_10398_1_1515 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_649 (ec99905_10398_1_137 e) (ec99905_10398_1_1515 e) (ec99905_10398_1_1541 e)

private theorem ec99905_10398_1_1612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_591 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_217 (ec99905_10398_1_957 e) ec99905_10398_1_879 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_591 e) (nat_lit 0) ec99905_10398_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10398_1_1000 e)) (ec99905_10398_1_1004 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1426 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1011 e ec99905_10398_1_336 ec99905_10398_1_758 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1000 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_412 e) (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1010 e) (ec99905_10398_1_1008 e ec99905_10398_1_19 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e) (ec99905_10398_1_1325 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_377 e)).1) (ec99905_10398_1_1011 e ec99905_10398_1_346 ec99905_10398_1_614 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1000 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_159 (nat_lit 0) ec99905_10398_1_331 (ec99905_10398_1_1010 e) (ec99905_10398_1_1008 e ec99905_10398_1_63 ec99905_10398_1_159 (ec99905_10398_1_851 e) (ec99905_10398_1_999 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 (Nat.add ec99905_10398_1_300 ec99905_10398_1_391) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_159 (nat_lit 0) (ec99905_10398_1_94 ec99905_10398_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99905_10398_1_575) (ec99905_10398_1_580 ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248 ec99905_10398_1_568) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_10398_1_575 ec99905_10398_1_300 ec99905_10398_1_391 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_10398_1_575 ec99905_10398_1_185 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_10398_1_575 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99905_10398_1_575) (ec99905_10398_1_583 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_10398_1_998) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99905_10398_1_575 ec99905_10398_1_134 ec99905_10398_1_159 ec99905_10398_1_222 ec99905_10398_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_10398_1_575 ec99905_10398_1_86 ec99905_10398_1_98 (nat_lit 4) (ec99905_10398_1_580 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_10398_1_998)) (ec99905_10398_1_583 ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248 ec99905_10398_1_568) ec99905_10398_1_468)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1000 e) (ec99905_10398_1_560 e) (ec99905_10398_1_591 e) ec99905_10398_1_499 ec99905_10398_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10398_1_1000 e) (ec99905_10398_1_412 e) ec99905_10398_1_159 ec99905_10398_1_236 ec99905_10398_1_316 (ec99905_10398_1_1004 e ec99905_10398_1_19 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e) (ec99905_10398_1_1325 e)) (ec99905_10398_1_1004 e ec99905_10398_1_63 ec99905_10398_1_159 (ec99905_10398_1_851 e) (ec99905_10398_1_999 e))) (ec99905_10398_1_1008 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1426 e)) (ec99905_10398_1_449 e))))

private theorem ec99905_10398_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_591 e) (ec99905_10398_1_1068 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1068 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec99905_10398_1_591 e) (ec99905_10398_1_1068 e)).2 ((ec99905_10398_1_561 e).2 (ec99905_10398_1_1612 e))

private theorem ec99905_10398_1_1614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_643 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_641) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e)

private theorem ec99905_10398_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_641 (ec99905_10398_1_1562 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e)

private theorem ec99905_10398_1_1616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_635 (ec99905_10398_1_1510 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_635 (ec99905_10398_1_491 e) (ec99905_10398_1_1510 e) (ec99905_10398_1_1609 e)

private theorem ec99905_10398_1_1617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_637 (ec99905_10398_1_1511 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_637 (ec99905_10398_1_491 e) (ec99905_10398_1_1511 e) (ec99905_10398_1_1611 e)

private theorem ec99905_10398_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_611 (ec99905_10398_1_1558 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e) (ec99905_10398_1_1615 e)

private theorem ec99905_10398_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_619 (ec99905_10398_1_1501 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_619 (ec99905_10398_1_1200 e) (ec99905_10398_1_1501 e) (ec99905_10398_1_1616 e)

private theorem ec99905_10398_1_1621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_622 (ec99905_10398_1_1502 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_622 (ec99905_10398_1_1200 e) (ec99905_10398_1_1502 e) (ec99905_10398_1_1617 e)

private theorem ec99905_10398_1_1623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add (nat_lit 0) ec99905_10398_1_331) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1432 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_819 e) (nat_lit 0) ec99905_10398_1_331 (ec99905_10398_1_1434 e) (ec99905_10398_1_1431 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_1392 e) (ec99905_10398_1_1427 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_819 e) (ec99905_10398_1_217 (ec99905_10398_1_1126 e) ec99905_10398_1_849 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_819 e) (nat_lit 0) ec99905_10398_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10398_1_1157 e)) (ec99905_10398_1_1152 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_839 e) (ec99905_10398_1_1153 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1159 e ec99905_10398_1_272 ec99905_10398_1_746 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1157 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_592 e) (nat_lit 0) ec99905_10398_1_204 (ec99905_10398_1_1160 e) (ec99905_10398_1_1158 e (nat_lit 1) (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1467 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) (Nat.add ec99905_10398_1_339 ec99905_10398_1_406) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_592 e) (nat_lit 0) ec99905_10398_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10398_1_794 e)) (ec99905_10398_1_793 e (nat_lit 1) (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec99905_10398_1_1216 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_794 e) ec99905_10398_1_339 ec99905_10398_1_406 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_794 e) ec99905_10398_1_237 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_794 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_88 e) (nat_lit 0) ec99905_10398_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_794 e)) (ec99905_10398_1_801 e ec99905_10398_1_9 (ec99905_10398_1_88 e) (ec99905_10398_1_636 e) (ec99905_10398_1_797 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_23 e)).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_794 e) (ec99905_10398_1_164 e) (ec99905_10398_1_592 e) ec99905_10398_1_273 ec99905_10398_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_794 e) (ec99905_10398_1_88 e) ec99905_10398_1_177 (nat_lit 5) (ec99905_10398_1_793 e ec99905_10398_1_9 (ec99905_10398_1_88 e) (ec99905_10398_1_636 e) (ec99905_10398_1_797 e))) (ec99905_10398_1_801 e (nat_lit 1) (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec99905_10398_1_1216 e)) (ec99905_10398_1_941 e))))) (ec99905_10398_1_1159 e ec99905_10398_1_336 ec99905_10398_1_625 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1157 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_396 (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1160 e) (ec99905_10398_1_1158 e ec99905_10398_1_19 ec99905_10398_1_396 (ec99905_10398_1_629 e) (ec99905_10398_1_1436 e)) ec99905_10398_1_1506) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1157 e) (ec99905_10398_1_772 e) (ec99905_10398_1_819 e) ec99905_10398_1_425 ec99905_10398_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10398_1_1157 e) (ec99905_10398_1_592 e) ec99905_10398_1_396 ec99905_10398_1_211 ec99905_10398_1_236 (ec99905_10398_1_1152 e (nat_lit 1) (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1467 e)) (ec99905_10398_1_1152 e ec99905_10398_1_19 ec99905_10398_1_396 (ec99905_10398_1_629 e) (ec99905_10398_1_1436 e))) (ec99905_10398_1_1158 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_839 e) (ec99905_10398_1_1153 e)) (ec99905_10398_1_776 e))))))

private theorem ec99905_10398_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_952 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_217 (ec99905_10398_1_1227 e) (ec99905_10398_1_340 ec99905_10398_1_732) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_952 e) (nat_lit 0) ec99905_10398_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10398_1_1242 e)) (ec99905_10398_1_1245 e ec99905_10398_1_63 (ec99905_10398_1_952 e) (ec99905_10398_1_967 e) (ec99905_10398_1_1247 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1250 e ec99905_10398_1_336 ec99905_10398_1_732 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1242 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_748 e) (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1251 e) (ec99905_10398_1_1244 e ec99905_10398_1_19 (ec99905_10398_1_748 e) ec99905_10398_1_473 (ec99905_10398_1_1454 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) (Nat.add ec99905_10398_1_298 ec99905_10398_1_398) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_748 e) (nat_lit 0) (ec99905_10398_1_89 ec99905_10398_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10398_1_1021 e)) (ec99905_10398_1_1016 e ec99905_10398_1_2 (ec99905_10398_1_748 e) (ec99905_10398_1_542 e) (ec99905_10398_1_1015 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1021 e) ec99905_10398_1_298 ec99905_10398_1_398 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_1021 e) ec99905_10398_1_197 Bool.false (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1021 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_440 e) (nat_lit 0) ec99905_10398_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1021 e)) (ec99905_10398_1_1018 e (nat_lit 1) (ec99905_10398_1_440 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10398_1_1340 e)) (ec99905_10398_1_122 e ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 100))).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1021 e) (ec99905_10398_1_489 e) (ec99905_10398_1_748 e) ec99905_10398_1_206 ec99905_10398_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1021 e) (ec99905_10398_1_440 e) ec99905_10398_1_104 (nat_lit 7) (ec99905_10398_1_1016 e (nat_lit 1) (ec99905_10398_1_440 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10398_1_1340 e))) (ec99905_10398_1_1018 e ec99905_10398_1_2 (ec99905_10398_1_748 e) (ec99905_10398_1_542 e) (ec99905_10398_1_1015 e)) (ec99905_10398_1_1122 e))))) (ec99905_10398_1_1250 e ec99905_10398_1_272 ec99905_10398_1_615 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1242 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_396 (nat_lit 0) ec99905_10398_1_204 (ec99905_10398_1_1251 e) (ec99905_10398_1_1244 e (nat_lit 1) ec99905_10398_1_396 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1485 e)) ec99905_10398_1_1506) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1242 e) (ec99905_10398_1_919 e) (ec99905_10398_1_952 e) ec99905_10398_1_421 ec99905_10398_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10398_1_1242 e) (ec99905_10398_1_748 e) ec99905_10398_1_396 ec99905_10398_1_236 ec99905_10398_1_211 (ec99905_10398_1_1245 e ec99905_10398_1_19 (ec99905_10398_1_748 e) ec99905_10398_1_473 (ec99905_10398_1_1454 e)) (ec99905_10398_1_1245 e (nat_lit 1) ec99905_10398_1_396 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1485 e))) (ec99905_10398_1_1244 e ec99905_10398_1_63 (ec99905_10398_1_952 e) (ec99905_10398_1_967 e) (ec99905_10398_1_1247 e)) (ec99905_10398_1_914 e))))

private theorem ec99905_10398_1_1628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec99905_10398_1_799 e)) (Nat.mul (nat_lit 7) ec99905_10398_1_953) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_799 e) ec99905_10398_1_953 (nat_lit 7) (ec99905_10398_1_1565 e ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e) (ec99905_10398_1_1615 e))

private theorem ec99905_10398_1_1629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e))) (Nat.mul (nat_lit 64) ec99905_10398_1_947) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1573 e (ec99905_10398_1_799 e) ec99905_10398_1_947 (nat_lit 64) (ec99905_10398_1_1566 e ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e) (ec99905_10398_1_1615 e))

private theorem ec99905_10398_1_1630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) ec99905_10398_1_614 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add ec99905_10398_1_346 ec99905_10398_1_614) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1435 e ec99905_10398_1_346 ec99905_10398_1_614 Bool.false Bool.false (ec99905_10398_1_1623 e)

private theorem ec99905_10398_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_10398_1_1200 e)) (Nat.mul (nat_lit 4) ec99905_10398_1_962) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1530 e (ec99905_10398_1_1200 e) ec99905_10398_1_962 (nat_lit 4) (ec99905_10398_1_1524 e ec99905_10398_1_619 (ec99905_10398_1_1200 e) (ec99905_10398_1_1501 e) (ec99905_10398_1_1616 e))

private theorem ec99905_10398_1_1633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_10398_1_1200 e)) (Nat.mul (nat_lit 4) ec99905_10398_1_963) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e (ec99905_10398_1_1200 e) ec99905_10398_1_963 (nat_lit 4) (ec99905_10398_1_1539 e ec99905_10398_1_622 (ec99905_10398_1_1200 e) (ec99905_10398_1_1502 e) (ec99905_10398_1_1617 e))

private theorem ec99905_10398_1_1634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1191 e) ec99905_10398_1_780 → @Eq Real (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_964 ec99905_10398_1_780) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) ec99905_10398_1_964 ec99905_10398_1_780 (ec99905_10398_1_1522 e ec99905_10398_1_619 (ec99905_10398_1_1200 e) (ec99905_10398_1_1501 e) (ec99905_10398_1_1616 e))

private theorem ec99905_10398_1_1635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_10398_1_591 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_412 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) (Nat.add ec99905_10398_1_623 ec99905_10398_1_498) (ec99905_10398_1_591 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_412 e)) (ec99905_10398_1_142 (nat_lit 1)) (Nat.mul (nat_lit 2) ec99905_10398_1_243) (ec99905_10398_1_1003 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_10398_1_1428 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1007 e) (ec99905_10398_1_412 e) ec99905_10398_1_243 (nat_lit 2) (ec99905_10398_1_1001 e ec99905_10398_1_28 (ec99905_10398_1_412 e) (ec99905_10398_1_631 e) (ec99905_10398_1_1326 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1007 e) ec99905_10398_1_623 ec99905_10398_1_498 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_10398_1_1007 e) (ec99905_10398_1_591 e) (ec99905_10398_1_560 e) ec99905_10398_1_186 ec99905_10398_1_493 (ec99905_10398_1_1001 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_10398_1_1428 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10398_1_1007 e) (ec99905_10398_1_412 e) ec99905_10398_1_159 ec99905_10398_1_260 ec99905_10398_1_312 (ec99905_10398_1_1433 e) (ec99905_10398_1_1003 e ec99905_10398_1_58 ec99905_10398_1_159 (ec99905_10398_1_853 e) (ec99905_10398_1_1005 e))) (ec99905_10398_1_449 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1007 e) ec99905_10398_1_159 (ec99905_10398_1_412 e) ec99905_10398_1_330 ec99905_10398_1_260 (ec99905_10398_1_1001 e ec99905_10398_1_58 ec99905_10398_1_159 (ec99905_10398_1_853 e) (ec99905_10398_1_1005 e)) (ec99905_10398_1_1433 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) (Nat.add ec99905_10398_1_490 ec99905_10398_1_644) ec99905_10398_1_159 (ec99905_10398_1_412 e) (ec99905_10398_1_138 ec99905_10398_1_57) (ec99905_10398_1_151 ec99905_10398_1_2) (ec99905_10398_1_832 e ec99905_10398_1_57 ec99905_10398_1_159 (ec99905_10398_1_627 e) (ec99905_10398_1_836 e)) (ec99905_10398_1_833 e ec99905_10398_1_2 (ec99905_10398_1_412 e) ec99905_10398_1_263 (ec99905_10398_1_1243 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_10398_1_850 e ec99905_10398_1_490 ec99905_10398_1_644 Bool.false Bool.true (ec99905_10398_1_846 e ec99905_10398_1_159 ec99905_10398_1_134 ec99905_10398_1_309 ec99905_10398_1_269 (ec99905_10398_1_833 e ec99905_10398_1_57 ec99905_10398_1_159 (ec99905_10398_1_627 e) (ec99905_10398_1_836 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_835 e) ec99905_10398_1_86 ec99905_10398_1_219 (nat_lit 4) (ec99905_10398_1_1401 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_10398_1_159 ec99905_10398_1_134 ec99905_10398_1_468)) (ec99905_10398_1_850 e ec99905_10398_1_462 ec99905_10398_1_341 Bool.false Bool.true (ec99905_10398_1_846 e ec99905_10398_1_167 (ec99905_10398_1_412 e) ec99905_10398_1_239 ec99905_10398_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_835 e) ec99905_10398_1_86 ec99905_10398_1_218 (nat_lit 6) (ec99905_10398_1_833 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10398_1_1344 e))) (ec99905_10398_1_832 e ec99905_10398_1_2 (ec99905_10398_1_412 e) ec99905_10398_1_263 (ec99905_10398_1_1243 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_10398_1_167 (ec99905_10398_1_452 e) (ec99905_10398_1_412 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) (Nat.add ec99905_10398_1_508 ec99905_10398_1_519) ec99905_10398_1_167 (ec99905_10398_1_452 e) (Nat.mul (nat_lit 6) ec99905_10398_1_208) (ec99905_10398_1_136 ec99905_10398_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_866 e) ec99905_10398_1_86 ec99905_10398_1_208 (nat_lit 6) (ec99905_10398_1_863 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec99905_10398_1_1348 e))) (ec99905_10398_1_867 e ec99905_10398_1_34 (ec99905_10398_1_452 e) ec99905_10398_1_252 (ec99905_10398_1_1256 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_866 e) ec99905_10398_1_508 ec99905_10398_1_519 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_866 e) ec99905_10398_1_441 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_866 e) ec99905_10398_1_86 (ec99905_10398_1_143 e) ec99905_10398_1_194 ec99905_10398_1_311 (ec99905_10398_1_867 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec99905_10398_1_1348 e)) (ec99905_10398_1_863 e ec99905_10398_1_73 (ec99905_10398_1_143 e) (ec99905_10398_1_646 e) (ec99905_10398_1_859 e)) (ec99905_10398_1_178 (ec99905_10398_1_651 e) (ec99905_10398_1_340 ec99905_10398_1_615) ec99905_10398_1_86 (ec99905_10398_1_143 e) ec99905_10398_1_204 ec99905_10398_1_316 (ec99905_10398_1_736 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1311 e)) (ec99905_10398_1_737 e ec99905_10398_1_63 (ec99905_10398_1_143 e) ec99905_10398_1_469 (ec99905_10398_1_735 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_741 e) ec99905_10398_1_336 ec99905_10398_1_615 Bool.false Bool.false (ec99905_10398_1_751 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 (nat_lit 0) ec99905_10398_1_242 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_741 e)) (ec99905_10398_1_736 e ec99905_10398_1_19 ec99905_10398_1_172 ec99905_10398_1_278 (ec99905_10398_1_1148 e)) ec99905_10398_1_596) (ec99905_10398_1_751 e ec99905_10398_1_351 (ec99905_10398_1_143 e) ec99905_10398_1_421 ec99905_10398_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10398_1_741 e) ec99905_10398_1_172 ec99905_10398_1_86 ec99905_10398_1_236 ec99905_10398_1_211 (ec99905_10398_1_737 e ec99905_10398_1_19 ec99905_10398_1_172 ec99905_10398_1_278 (ec99905_10398_1_1148 e)) (ec99905_10398_1_737 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1311 e))) (ec99905_10398_1_736 e ec99905_10398_1_63 (ec99905_10398_1_143 e) ec99905_10398_1_469 (ec99905_10398_1_735 e)) (ec99905_10398_1_368 e ec_h0)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_866 e) (ec99905_10398_1_225 e) (ec99905_10398_1_452 e) ec99905_10398_1_349 ec99905_10398_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_866 e) (ec99905_10398_1_143 e) ec99905_10398_1_321 (nat_lit 6) (ec99905_10398_1_867 e ec99905_10398_1_73 (ec99905_10398_1_143 e) (ec99905_10398_1_646 e) (ec99905_10398_1_859 e))) (ec99905_10398_1_863 e ec99905_10398_1_34 (ec99905_10398_1_452 e) ec99905_10398_1_252 (ec99905_10398_1_1256 e)) (ec99905_10398_1_845 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_10398_1_412 e) (ec99905_10398_1_452 e) (ec99905_10398_1_285 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_835 e) ec99905_10398_1_246 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_835 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_835 e)) (ec99905_10398_1_1401 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec99905_10398_1_1636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add ec99905_10398_1_328 ec99905_10398_1_380) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1084 e ec99905_10398_1_166 (ec99905_10398_1_655 e) ec99905_10398_1_328 ec99905_10398_1_380 (ec99905_10398_1_1091 e ec99905_10398_1_86 ec99905_10398_1_280 (nat_lit 20000) (ec99905_10398_1_1078 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec99905_10398_1_1470 e))) (ec99905_10398_1_1080 e ec99905_10398_1_124 (ec99905_10398_1_655 e) ec99905_10398_1_774 (ec99905_10398_1_1079 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) (Nat.add ec99905_10398_1_344 ec99905_10398_1_960) ec99905_10398_1_166 (ec99905_10398_1_655 e) (Nat.mul (nat_lit 20000) ec99905_10398_1_283) (ec99905_10398_1_231 ec99905_10398_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_1104 e) ec99905_10398_1_86 ec99905_10398_1_283 (nat_lit 20000) (ec99905_10398_1_1109 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80012)) (ec99905_10398_1_1473 e))) (ec99905_10398_1_1106 e ec99905_10398_1_97 (ec99905_10398_1_655 e) (ec99905_10398_1_820 e) (ec99905_10398_1_1110 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_10398_1_1112 e ec99905_10398_1_344 ec99905_10398_1_960 Bool.false Bool.false (ec99905_10398_1_1111 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_233 e) (nat_lit 0) ec99905_10398_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1104 e)) (ec99905_10398_1_1109 e ec99905_10398_1_21 (ec99905_10398_1_233 e) ec99905_10398_1_276 (ec99905_10398_1_1456 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_156 (ec99905_10398_1_233 e) ec99905_10398_1_295 (ec99905_10398_1_1026 e ec_h0))) (ec99905_10398_1_1112 e ec99905_10398_1_550 ec99905_10398_1_726 Bool.false Bool.false (ec99905_10398_1_1111 e ec99905_10398_1_166 (ec99905_10398_1_502 e) ec99905_10398_1_327 ec99905_10398_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1104 e) ec99905_10398_1_86 ec99905_10398_1_275 (nat_lit 20000) (ec99905_10398_1_1106 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80012)) (ec99905_10398_1_1473 e))) (ec99905_10398_1_1109 e ec99905_10398_1_80 (ec99905_10398_1_502 e) (ec99905_10398_1_505 e) (ec99905_10398_1_1407 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) (Nat.add ec99905_10398_1_538 ec99905_10398_1_527) ec99905_10398_1_166 (ec99905_10398_1_502 e) (Nat.mul (nat_lit 20000) ec99905_10398_1_195) (ec99905_10398_1_148 ec99905_10398_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_890 e) ec99905_10398_1_86 ec99905_10398_1_195 (nat_lit 20000) (ec99905_10398_1_885 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec99905_10398_1_1368 e))) (ec99905_10398_1_876 e ec99905_10398_1_14 (ec99905_10398_1_502 e) ec99905_10398_1_289 (ec99905_10398_1_1264 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_890 e) ec99905_10398_1_538 ec99905_10398_1_527 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_890 e) ec99905_10398_1_485 Bool.false (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_890 e) ec99905_10398_1_146 (ec99905_10398_1_137 e) ec99905_10398_1_259 ec99905_10398_1_326 (ec99905_10398_1_895 e ec99905_10398_1_86 ec99905_10398_1_207 (nat_lit 100) (ec99905_10398_1_876 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec99905_10398_1_1368 e))) (ec99905_10398_1_885 e ec99905_10398_1_51 (ec99905_10398_1_137 e) (ec99905_10398_1_663 e) (ec99905_10398_1_874 e)) (ec99905_10398_1_1343 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_890 e) (ec99905_10398_1_232 e) (ec99905_10398_1_502 e) ec99905_10398_1_360 ec99905_10398_1_292 (ec99905_10398_1_895 e (ec99905_10398_1_137 e) ec99905_10398_1_307 (nat_lit 200) (ec99905_10398_1_876 e ec99905_10398_1_51 (ec99905_10398_1_137 e) (ec99905_10398_1_663 e) (ec99905_10398_1_874 e))) (ec99905_10398_1_885 e ec99905_10398_1_14 (ec99905_10398_1_502 e) ec99905_10398_1_289 (ec99905_10398_1_1264 e)) (ec99905_10398_1_385 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1104 e) (ec99905_10398_1_628 e) (ec99905_10398_1_655 e) ec99905_10398_1_558 ec99905_10398_1_372 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10398_1_1104 e) (ec99905_10398_1_233 e) (ec99905_10398_1_502 e) ec99905_10398_1_318 ec99905_10398_1_354 (ec99905_10398_1_1106 e ec99905_10398_1_21 (ec99905_10398_1_233 e) ec99905_10398_1_276 (ec99905_10398_1_1456 e)) (ec99905_10398_1_1106 e ec99905_10398_1_80 (ec99905_10398_1_502 e) (ec99905_10398_1_505 e) (ec99905_10398_1_1407 e))) (ec99905_10398_1_1109 e ec99905_10398_1_97 (ec99905_10398_1_655 e) (ec99905_10398_1_820 e) (ec99905_10398_1_1110 e)) (ec99905_10398_1_1314 e ec_h0)))))

private theorem ec99905_10398_1_1637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add ec99905_10398_1_435 ec99905_10398_1_1052) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1275 e ec99905_10398_1_435 ec99905_10398_1_1052 Bool.true Bool.false (ec99905_10398_1_1273 e ec99905_10398_1_405 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1272 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_381 (ec99905_10398_1_1280 e) (ec99905_10398_1_1589 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99905_10398_1_1275 e ec99905_10398_1_922 ec99905_10398_1_539 Bool.false Bool.false (ec99905_10398_1_1273 e ec99905_10398_1_904 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1272 e) ec99905_10398_1_351 (ec99905_10398_1_143 e) ec99905_10398_1_664 ec99905_10398_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10398_1_1272 e) ec99905_10398_1_172 ec99905_10398_1_86 ec99905_10398_1_442 ec99905_10398_1_374 (ec99905_10398_1_1267 e ec99905_10398_1_128 ec99905_10398_1_172 (ec99905_10398_1_968 e) (ec99905_10398_1_1508 e)) (ec99905_10398_1_1267 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92)) (ec99905_10398_1_1588 e))) (ec99905_10398_1_1269 e ec99905_10398_1_179 (ec99905_10398_1_143 e) (ec99905_10398_1_1035 e) (ec99905_10398_1_1496 e)) (ec99905_10398_1_368 e ec_h0))) (ec99905_10398_1_1273 e ec99905_10398_1_492 Bool.false (nat_lit 5) (ec99905_10398_1_1277 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 (nat_lit 0) ec99905_10398_1_438 (ec99905_10398_1_1280 e) (ec99905_10398_1_1269 e ec99905_10398_1_128 ec99905_10398_1_172 (ec99905_10398_1_968 e) (ec99905_10398_1_1508 e)) ec99905_10398_1_436)))

private theorem ec99905_10398_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1191 e) ec99905_10398_1_765 → @Eq Real (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_965 ec99905_10398_1_765) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) ec99905_10398_1_965 ec99905_10398_1_765 (ec99905_10398_1_1540 e ec99905_10398_1_622 (ec99905_10398_1_1200 e) (ec99905_10398_1_1502 e) (ec99905_10398_1_1617 e))

private theorem ec99905_10398_1_1639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.mul (Nat.succ (nat_lit 9)) ec99905_10398_1_577) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1085 e ec99905_10398_1_577 Bool.false (nat_lit 9) (ec99905_10398_1_1636 e ec_h0)

private theorem ec99905_10398_1_1641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) ec99905_10398_1_366 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add ec99905_10398_1_606 ec99905_10398_1_366) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1093 e ec99905_10398_1_606 ec99905_10398_1_366 Bool.false Bool.true (ec99905_10398_1_1639 e ec_h0)

private theorem ec99905_10398_1_1643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_597 (ec99905_10398_1_1491 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_597 (ec99905_10398_1_1241 e) (ec99905_10398_1_1491 e) (ec99905_10398_1_1620 e)

private theorem ec99905_10398_1_1644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_1241 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_597) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_597 (ec99905_10398_1_1241 e) (ec99905_10398_1_1491 e) (ec99905_10398_1_1620 e)

private theorem ec99905_10398_1_1645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1241 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_597) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_597 (ec99905_10398_1_1241 e) (ec99905_10398_1_1491 e) (ec99905_10398_1_1620 e)

private theorem ec99905_10398_1_1646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) ec99905_10398_1_1318 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add ec99905_10398_1_1119 ec99905_10398_1_1318) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1275 e ec99905_10398_1_1119 ec99905_10398_1_1318 Bool.true Bool.false (ec99905_10398_1_1637 e ec_h0)

private theorem ec99905_10398_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_599 (ec99905_10398_1_1494 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_599 (ec99905_10398_1_1241 e) (ec99905_10398_1_1494 e) (ec99905_10398_1_1621 e)

private theorem ec99905_10398_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_1241 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_599) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_599 (ec99905_10398_1_1241 e) (ec99905_10398_1_1494 e) (ec99905_10398_1_1621 e)

private theorem ec99905_10398_1_1649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1241 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_599) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_599 (ec99905_10398_1_1241 e) (ec99905_10398_1_1494 e) (ec99905_10398_1_1621 e)

private theorem ec99905_10398_1_1650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_819 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_598) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e) (ec99905_10398_1_1619 e)

private theorem ec99905_10398_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_819 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_598) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e) (ec99905_10398_1_1619 e)

private theorem ec99905_10398_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_598 (ec99905_10398_1_1554 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e) (ec99905_10398_1_1619 e)

private theorem ec99905_10398_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add ec99905_10398_1_606 ec99905_10398_1_366) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1641 e ec_h0 (ec99905_10398_1_1085 e ec99905_10398_1_306 Bool.true (nat_lit 199551) (ec99905_10398_1_1087 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1082 e)) (ec99905_10398_1_1484 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec99905_10398_1_1658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1207 e) ec99905_10398_1_971 → @Eq Real (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_948 ec99905_10398_1_971) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) ec99905_10398_1_948 ec99905_10398_1_971 (ec99905_10398_1_1645 e)

private theorem ec99905_10398_1_1661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1207 e) ec99905_10398_1_973 → @Eq Real (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_949 ec99905_10398_1_973) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) ec99905_10398_1_949 ec99905_10398_1_973 (ec99905_10398_1_1649 e)

private theorem ec99905_10398_1_1662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_491 e) (ec99905_10398_1_235 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_997 ec99905_10398_1_974) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1528 e (ec99905_10398_1_235 e) (ec99905_10398_1_491 e) ec99905_10398_1_997 ec99905_10398_1_974 (ec99905_10398_1_1531 e (ec99905_10398_1_137 e) ec99905_10398_1_981 (nat_lit 1000) (ec99905_10398_1_1522 e ec99905_10398_1_653 (ec99905_10398_1_137 e) (ec99905_10398_1_1512 e) (ec99905_10398_1_1526 e))) (ec99905_10398_1_1524 e ec99905_10398_1_635 (ec99905_10398_1_491 e) (ec99905_10398_1_1510 e) (ec99905_10398_1_1609 e))

private theorem ec99905_10398_1_1663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_997 ec99905_10398_1_974) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1662 e (ec99905_10398_1_384 e)

private theorem ec99905_10398_1_1664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_569) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_569 (ec99905_10398_1_502 e) (ec99905_10398_1_1483 e) (ec99905_10398_1_1643 e)

private theorem ec99905_10398_1_1665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_569 (ec99905_10398_1_1483 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_569 (ec99905_10398_1_502 e) (ec99905_10398_1_1483 e) (ec99905_10398_1_1643 e)

private theorem ec99905_10398_1_1666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_502 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_569) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_569 (ec99905_10398_1_502 e) (ec99905_10398_1_1483 e) (ec99905_10398_1_1643 e)

private theorem ec99905_10398_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_772 e) ec99905_10398_1_1019 → @Eq Real (ec99905_10398_1_819 e) (ec99905_10398_1_772 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_935 ec99905_10398_1_1019) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_819 e) (ec99905_10398_1_772 e) ec99905_10398_1_935 ec99905_10398_1_1019 (ec99905_10398_1_1651 e)

private theorem ec99905_10398_1_1668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_491 e) (ec99905_10398_1_235 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_995 ec99905_10398_1_969) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1546 e (ec99905_10398_1_235 e) (ec99905_10398_1_491 e) ec99905_10398_1_995 ec99905_10398_1_969 (ec99905_10398_1_1551 e (ec99905_10398_1_137 e) ec99905_10398_1_980 (nat_lit 1000) (ec99905_10398_1_1540 e ec99905_10398_1_649 (ec99905_10398_1_137 e) (ec99905_10398_1_1515 e) (ec99905_10398_1_1541 e))) (ec99905_10398_1_1539 e ec99905_10398_1_637 (ec99905_10398_1_491 e) (ec99905_10398_1_1511 e) (ec99905_10398_1_1611 e))

private theorem ec99905_10398_1_1669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_995 ec99905_10398_1_969) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1668 e (ec99905_10398_1_384 e)

private theorem ec99905_10398_1_1670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_576) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_576 (ec99905_10398_1_502 e) (ec99905_10398_1_1486 e) (ec99905_10398_1_1647 e)

private theorem ec99905_10398_1_1671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_576 (ec99905_10398_1_1486 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_576 (ec99905_10398_1_502 e) (ec99905_10398_1_1486 e) (ec99905_10398_1_1647 e)

private theorem ec99905_10398_1_1672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_502 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_576) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_576 (ec99905_10398_1_502 e) (ec99905_10398_1_1486 e) (ec99905_10398_1_1647 e)

private theorem ec99905_10398_1_1675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_659 e) (ec99905_10398_1_952 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_10398_1_659 e) (ec99905_10398_1_952 e)).1 (ec99905_10398_1_217 (ec99905_10398_1_1024 e) ec99905_10398_1_849 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_659 e) (nat_lit 0) ec99905_10398_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10398_1_1046 e)) (ec99905_10398_1_1048 e ec99905_10398_1_63 (ec99905_10398_1_659 e) (ec99905_10398_1_684 e) (ec99905_10398_1_1050 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1053 e ec99905_10398_1_272 ec99905_10398_1_746 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1046 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_481 e) (nat_lit 0) ec99905_10398_1_204 (ec99905_10398_1_1055 e) (ec99905_10398_1_1049 e (nat_lit 1) (ec99905_10398_1_481 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1441 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_10398_1_143 e) ec99905_10398_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1) (ec99905_10398_1_1053 e ec99905_10398_1_336 ec99905_10398_1_625 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1046 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_143 e) (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1055 e) (ec99905_10398_1_1049 e ec99905_10398_1_19 (ec99905_10398_1_143 e) (ec99905_10398_1_562 e) (ec99905_10398_1_1366 e)) (ec99905_10398_1_908 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1046 e) (ec99905_10398_1_605 e) (ec99905_10398_1_659 e) ec99905_10398_1_425 ec99905_10398_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10398_1_1046 e) (ec99905_10398_1_481 e) (ec99905_10398_1_143 e) ec99905_10398_1_211 ec99905_10398_1_236 (ec99905_10398_1_1048 e (nat_lit 1) (ec99905_10398_1_481 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1441 e)) (ec99905_10398_1_1048 e ec99905_10398_1_19 (ec99905_10398_1_143 e) (ec99905_10398_1_562 e) (ec99905_10398_1_1366 e))) (ec99905_10398_1_1049 e ec99905_10398_1_63 (ec99905_10398_1_659 e) (ec99905_10398_1_684 e) (ec99905_10398_1_1050 e)) (ec99905_10398_1_608 e))))) (ec99905_10398_1_1627 e)

private theorem ec99905_10398_1_1676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add ec99905_10398_1_1131 ec99905_10398_1_1043) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1275 e ec99905_10398_1_1131 ec99905_10398_1_1043 Bool.false Bool.false (ec99905_10398_1_1275 e ec99905_10398_1_972 ec99905_10398_1_731 Bool.false Bool.false (ec99905_10398_1_1278 e (ec99905_10398_1_591 e) (ec99905_10398_1_560 e) ec99905_10398_1_428 ec99905_10398_1_814 (ec99905_10398_1_1267 e ec99905_10398_1_79 (ec99905_10398_1_591 e) (ec99905_10398_1_650 e) (ec99905_10398_1_1556 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10398_1_1272 e) (ec99905_10398_1_412 e) ec99905_10398_1_159 ec99905_10398_1_521 ec99905_10398_1_553 (ec99905_10398_1_1269 e ec99905_10398_1_270 (ec99905_10398_1_412 e) (ec99905_10398_1_1096 e) (ec99905_10398_1_1459 e)) (ec99905_10398_1_1269 e ec99905_10398_1_322 ec99905_10398_1_159 (ec99905_10398_1_1183 e) (ec99905_10398_1_1271 e))) (ec99905_10398_1_449 e)) (ec99905_10398_1_1278 e (ec99905_10398_1_412 e) (ec99905_10398_1_452 e) ec99905_10398_1_528 ec99905_10398_1_400 (ec99905_10398_1_1267 e ec99905_10398_1_270 (ec99905_10398_1_412 e) (ec99905_10398_1_1096 e) (ec99905_10398_1_1459 e)) (ec99905_10398_1_1587 e) (ec99905_10398_1_285 e))) (ec99905_10398_1_1275 e ec99905_10398_1_745 ec99905_10398_1_716 Bool.false Bool.false (ec99905_10398_1_1278 e ec99905_10398_1_159 ec99905_10398_1_134 ec99905_10398_1_546 ec99905_10398_1_408 (ec99905_10398_1_1267 e ec99905_10398_1_322 ec99905_10398_1_159 (ec99905_10398_1_1183 e) (ec99905_10398_1_1271 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_1272 e) ec99905_10398_1_86 ec99905_10398_1_381 (nat_lit 4) (ec99905_10398_1_1589 e)) ec99905_10398_1_468) (ec99905_10398_1_1277 e (ec99905_10398_1_225 e) (ec99905_10398_1_452 e) ec99905_10398_1_533 ec99905_10398_1_400 (ec99905_10398_1_1274 e (ec99905_10398_1_143 e) ec99905_10398_1_484 (nat_lit 6) (ec99905_10398_1_1267 e ec99905_10398_1_179 (ec99905_10398_1_143 e) (ec99905_10398_1_1035 e) (ec99905_10398_1_1496 e))) (ec99905_10398_1_1587 e) (ec99905_10398_1_845 e)))

private theorem ec99905_10398_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_574 (ec99905_10398_1_1537 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e) (ec99905_10398_1_1652 e)

private theorem ec99905_10398_1_1678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_604 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_574) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e) (ec99905_10398_1_1652 e)

private theorem ec99905_10398_1_1679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_604 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_574) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e) (ec99905_10398_1_1652 e)

private theorem ec99905_10398_1_1681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1232) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1232 Bool.false (nat_lit 3199) (ec99905_10398_1_1663 e)

private theorem ec99905_10398_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_232 e) ec99905_10398_1_991 → @Eq Real (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_938 ec99905_10398_1_991) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) ec99905_10398_1_938 ec99905_10398_1_991 (ec99905_10398_1_1664 e)

private theorem ec99905_10398_1_1683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1231) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1231 Bool.false (nat_lit 3199) (ec99905_10398_1_1669 e)

private theorem ec99905_10398_1_1684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_232 e) ec99905_10398_1_989 → @Eq Real (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_939 ec99905_10398_1_989) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) ec99905_10398_1_939 ec99905_10398_1_989 (ec99905_10398_1_1670 e)

private theorem ec99905_10398_1_1685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_10398_1_412 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_60 (nat_lit 1) (ec99905_10398_1_591 e) (ec99905_10398_1_412 e) (ec99905_10398_1_1612 e) (ec99905_10398_1_1635 e ec_h0)

private theorem ec99905_10398_1_1687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_554) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_554 (ec99905_10398_1_227 e) (ec99905_10398_1_1479 e) (ec99905_10398_1_1665 e)

private theorem ec99905_10398_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_554 (ec99905_10398_1_1479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_554 (ec99905_10398_1_227 e) (ec99905_10398_1_1479 e) (ec99905_10398_1_1665 e)

private theorem ec99905_10398_1_1689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_554) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_554 (ec99905_10398_1_227 e) (ec99905_10398_1_1479 e) (ec99905_10398_1_1665 e)

private theorem ec99905_10398_1_1690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_551 (ec99905_10398_1_1480 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_551 (ec99905_10398_1_227 e) (ec99905_10398_1_1480 e) (ec99905_10398_1_1671 e)

private theorem ec99905_10398_1_1691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_551 (ec99905_10398_1_227 e) (ec99905_10398_1_1480 e) (ec99905_10398_1_1671 e)

private theorem ec99905_10398_1_1692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_551 (ec99905_10398_1_227 e) (ec99905_10398_1_1480 e) (ec99905_10398_1_1671 e)

private theorem ec99905_10398_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add ec99905_10398_1_786 ec99905_10398_1_760) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1093 e ec99905_10398_1_786 ec99905_10398_1_760 Bool.true Bool.true (ec99905_10398_1_1093 e ec99905_10398_1_389 ec99905_10398_1_607 Bool.false Bool.true (ec99905_10398_1_1085 e ec99905_10398_1_358 Bool.false (nat_lit 9) (ec99905_10398_1_1084 e ec99905_10398_1_156 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_335 (nat_lit 0) (ec99905_10398_1_1078 e ec99905_10398_1_8 ec99905_10398_1_156 ec99905_10398_1_293 (ec99905_10398_1_1450 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10398_1_1082 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_10398_1_156 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec99905_10398_1_1085 e ec99905_10398_1_570 Bool.true (nat_lit 63) (ec99905_10398_1_1087 e ec99905_10398_1_461 ec99905_10398_1_153 ec99905_10398_1_379 ec99905_10398_1_317 (ec99905_10398_1_1091 e ec99905_10398_1_429 ec99905_10398_1_357 (nat_lit 10) (ec99905_10398_1_1078 e ec99905_10398_1_66 ec99905_10398_1_429 ec99905_10398_1_467 (ec99905_10398_1_1393 e))) (ec99905_10398_1_1094 e ec99905_10398_1_86 ec99905_10398_1_281 (nat_lit 7) (ec99905_10398_1_1484 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 (Nat.add ec99905_10398_1_250 ec99905_10398_1_214) ec99905_10398_1_461 ec99905_10398_1_153 (Nat.mul (nat_lit 10) ec99905_10398_1_176) (Nat.mul (nat_lit 7) ec99905_10398_1_123) (ec99905_10398_1_700 ec99905_10398_1_429 ec99905_10398_1_176 (nat_lit 10) (ec99905_10398_1_696 ec99905_10398_1_39 ec99905_10398_1_429 ec99905_10398_1_245 ec99905_10398_1_697)) (ec99905_10398_1_704 ec99905_10398_1_86 ec99905_10398_1_123 (nat_lit 7) (ec99905_10398_1_694 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_10398_1_1120)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_10398_1_695 ec99905_10398_1_439 ec99905_10398_1_152 ec99905_10398_1_250 ec99905_10398_1_214 (ec99905_10398_1_704 ec99905_10398_1_429 ec99905_10398_1_180 (nat_lit 100) (ec99905_10398_1_694 ec99905_10398_1_39 ec99905_10398_1_429 ec99905_10398_1_245 ec99905_10398_1_697)) (ec99905_10398_1_700 ec99905_10398_1_86 ec99905_10398_1_126 (nat_lit 70) (ec99905_10398_1_696 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_10398_1_1120)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec99905_10398_1_1656 e ec_h0)

private theorem ec99905_10398_1_1694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_228 e) ec99905_10398_1_803 → @Eq Real (ec99905_10398_1_604 e) (ec99905_10398_1_228 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_928 ec99905_10398_1_803) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_604 e) (ec99905_10398_1_228 e) ec99905_10398_1_928 ec99905_10398_1_803 (ec99905_10398_1_1678 e)

private theorem ec99905_10398_1_1695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add (nat_lit 0) ec99905_10398_1_242) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1432 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1118 e) (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1434 e) (ec99905_10398_1_1431 e ec99905_10398_1_19 (ec99905_10398_1_1118 e) (ec99905_10398_1_1297 e) (ec99905_10398_1_1507 e)) (ec99905_10398_1_1675 e ec_h0)

private theorem ec99905_10398_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1241 e) ec99905_10398_1_951 → @LT.lt Real Real.instLT (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_931 ec99905_10398_1_951) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1532 e (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) ec99905_10398_1_931 ec99905_10398_1_951 (ec99905_10398_1_1689 e)

private theorem ec99905_10398_1_1698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1241 e) ec99905_10398_1_950 → @LT.lt Real Real.instLT (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_932 ec99905_10398_1_950) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1545 e (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) ec99905_10398_1_932 ec99905_10398_1_950 (ec99905_10398_1_1692 e)

private theorem ec99905_10398_1_1699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_535) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_535 (ec99905_10398_1_233 e) (ec99905_10398_1_1474 e) (ec99905_10398_1_1688 e)

private theorem ec99905_10398_1_1700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_535) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_535 (ec99905_10398_1_233 e) (ec99905_10398_1_1474 e) (ec99905_10398_1_1688 e)

private theorem ec99905_10398_1_1701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_535 (ec99905_10398_1_1474 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_535 (ec99905_10398_1_233 e) (ec99905_10398_1_1474 e) (ec99905_10398_1_1688 e)

private theorem ec99905_10398_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add ec99905_10398_1_346 ec99905_10398_1_614) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1630 e (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_1432 e) (ec99905_10398_1_1259 e) (ec99905_10398_1_1268 e) ec99905_10398_1_499 ec99905_10398_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_10398_1_1432 e) (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e) ec99905_10398_1_236 ec99905_10398_1_316 (ec99905_10398_1_1430 e ec99905_10398_1_19 (ec99905_10398_1_1118 e) (ec99905_10398_1_1297 e) (ec99905_10398_1_1507 e)) (ec99905_10398_1_1430 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_1392 e) (ec99905_10398_1_1427 e))) (ec99905_10398_1_1431 e (nat_lit 1) (ec99905_10398_1_1268 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1582 e)) (ec99905_10398_1_1260 e))

private theorem ec99905_10398_1_1703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) ec99905_10398_1_758 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add ec99905_10398_1_336 ec99905_10398_1_758) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1435 e ec99905_10398_1_336 ec99905_10398_1_758 Bool.true Bool.false (ec99905_10398_1_1695 e ec_h0)

private theorem ec99905_10398_1_1704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_868 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_547) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e) (ec99905_10398_1_1677 e)

private theorem ec99905_10398_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_547 (ec99905_10398_1_1513 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e) (ec99905_10398_1_1677 e)

private theorem ec99905_10398_1_1706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_868 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_547) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e) (ec99905_10398_1_1677 e)

private theorem ec99905_10398_1_1707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_520 (ec99905_10398_1_1476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_520 (ec99905_10398_1_233 e) (ec99905_10398_1_1476 e) (ec99905_10398_1_1690 e)

private theorem ec99905_10398_1_1708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_520) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_520 (ec99905_10398_1_233 e) (ec99905_10398_1_1476 e) (ec99905_10398_1_1690 e)

private theorem ec99905_10398_1_1709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_520) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_520 (ec99905_10398_1_233 e) (ec99905_10398_1_1476 e) (ec99905_10398_1_1690 e)

private theorem ec99905_10398_1_1712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_10398_1_587 (ec99905_10398_1_655 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) (Nat.add ec99905_10398_1_786 ec99905_10398_1_760) ec99905_10398_1_587 (ec99905_10398_1_655 e) (Nat.add ec99905_10398_1_325 ec99905_10398_1_376) (ec99905_10398_1_226 ec99905_10398_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10398_1_1082 e) ec99905_10398_1_156 ec99905_10398_1_455 ec99905_10398_1_325 ec99905_10398_1_376 (ec99905_10398_1_1080 e ec99905_10398_1_8 ec99905_10398_1_156 ec99905_10398_1_293 (ec99905_10398_1_1450 e)) (ec99905_10398_1_1094 e ec99905_10398_1_429 ec99905_10398_1_352 (nat_lit 64) (ec99905_10398_1_1080 e ec99905_10398_1_66 ec99905_10398_1_429 ec99905_10398_1_467 (ec99905_10398_1_1393 e)))) (ec99905_10398_1_1078 e ec99905_10398_1_124 (ec99905_10398_1_655 e) ec99905_10398_1_774 (ec99905_10398_1_1079 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_10398_1_1693 e ec_h0)

private theorem ec99905_10398_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_643 e) ec99905_10398_1_160 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_643 e) ec99905_10398_1_160) (ec99905_10398_1_655 e) ec99905_10398_1_587 (ec99905_10398_1_60 (nat_lit 64) (ec99905_10398_1_643 e) ec99905_10398_1_86 (ec99905_10398_1_1248 e ec_h0)) (ec99905_10398_1_1712 e ec_h0)

private theorem ec99905_10398_1_1715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_137 e) ec99905_10398_1_979 → @LE.le Real Real.instLE (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_909 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) ec99905_10398_1_909 ec99905_10398_1_979 (ec99905_10398_1_1700 e)

private theorem ec99905_10398_1_1716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_502 e) ec99905_10398_1_936 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) (ec99905_10398_1_502 e)) (Nat.add ec99905_10398_1_921 ec99905_10398_1_936) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1536 e (ec99905_10398_1_502 e) ec99905_10398_1_921 ec99905_10398_1_936 (ec99905_10398_1_1699 e)

private theorem ec99905_10398_1_1717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_10398_1_160 (ec99905_10398_1_643 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_10398_1_643 e) ec99905_10398_1_160 (ec99905_10398_1_1713 e ec_h0)

private theorem ec99905_10398_1_1718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_233 e)) (Nat.mul (nat_lit 2) ec99905_10398_1_917) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e (ec99905_10398_1_233 e) ec99905_10398_1_917 (nat_lit 2) (ec99905_10398_1_1708 e)

private theorem ec99905_10398_1_1720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_137 e) ec99905_10398_1_982 → @LE.le Real Real.instLE (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_920 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) ec99905_10398_1_920 ec99905_10398_1_982 (ec99905_10398_1_1709 e)

private theorem ec99905_10398_1_1721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_477 (ec99905_10398_1_1469 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_477 ec99905_10398_1_392 (ec99905_10398_1_1469 e) (ec99905_10398_1_1701 e)

private theorem ec99905_10398_1_1722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_477) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_477 ec99905_10398_1_392 (ec99905_10398_1_1469 e) (ec99905_10398_1_1701 e)

private theorem ec99905_10398_1_1723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_477) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_477 ec99905_10398_1_392 (ec99905_10398_1_1469 e) (ec99905_10398_1_1701 e)

private theorem ec99905_10398_1_1724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_604 e) ec99905_10398_1_926 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_868 e) (ec99905_10398_1_604 e)) (Nat.add ec99905_10398_1_912 ec99905_10398_1_926) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_868 e) (ec99905_10398_1_604 e) ec99905_10398_1_912 ec99905_10398_1_926 (ec99905_10398_1_1704 e)

private theorem ec99905_10398_1_1725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_661 e) ec99905_10398_1_978 → @Eq Real (ec99905_10398_1_868 e) (ec99905_10398_1_661 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_918 ec99905_10398_1_978) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_868 e) (ec99905_10398_1_661 e) ec99905_10398_1_918 ec99905_10398_1_978 (ec99905_10398_1_1706 e)

private theorem ec99905_10398_1_1727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_522 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_486) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_486 (ec99905_10398_1_522 e) (ec99905_10398_1_1471 e) (ec99905_10398_1_1707 e)

private theorem ec99905_10398_1_1728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_486 (ec99905_10398_1_1471 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_486 (ec99905_10398_1_522 e) (ec99905_10398_1_1471 e) (ec99905_10398_1_1707 e)

private theorem ec99905_10398_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_522 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_486) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_486 (ec99905_10398_1_522 e) (ec99905_10398_1_1471 e) (ec99905_10398_1_1707 e)

private theorem ec99905_10398_1_1730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_938 ec99905_10398_1_991) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1682 e (ec99905_10398_1_1530 e (ec99905_10398_1_137 e) ec99905_10398_1_979 (nat_lit 200) (ec99905_10398_1_1608 e))

private theorem ec99905_10398_1_1731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_938 ec99905_10398_1_991) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1730 e (ec99905_10398_1_385 e)

private theorem ec99905_10398_1_1733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_939 ec99905_10398_1_989) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1684 e (ec99905_10398_1_1547 e (ec99905_10398_1_137 e) ec99905_10398_1_982 (nat_lit 200) (ec99905_10398_1_1610 e))

private theorem ec99905_10398_1_1734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_939 ec99905_10398_1_989) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1733 e (ec99905_10398_1_385 e)

private theorem ec99905_10398_1_1735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_536) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e) (ec99905_10398_1_1705 e)

private theorem ec99905_10398_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_536 (ec99905_10398_1_1505 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e) (ec99905_10398_1_1705 e)

private theorem ec99905_10398_1_1737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_536) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e) (ec99905_10398_1_1705 e)

private theorem ec99905_10398_1_1739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_433 ec99905_10398_1_838 → @Eq Real ec99905_10398_1_433 ec99905_10398_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_901 ec99905_10398_1_838) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1528 e ec99905_10398_1_392 ec99905_10398_1_433 ec99905_10398_1_901 ec99905_10398_1_838 (ec99905_10398_1_1723 e)

private theorem ec99905_10398_1_1740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_301 e) ec99905_10398_1_927 → @Eq Real (ec99905_10398_1_522 e) (ec99905_10398_1_301 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_903 ec99905_10398_1_927) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_522 e) (ec99905_10398_1_301 e) ec99905_10398_1_903 ec99905_10398_1_927 (ec99905_10398_1_1729 e)

private theorem ec99905_10398_1_1741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_502 e) ec99905_10398_1_937 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) (Nat.add ec99905_10398_1_907 ec99905_10398_1_937) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e (ec99905_10398_1_522 e) (ec99905_10398_1_502 e) ec99905_10398_1_907 ec99905_10398_1_937 (ec99905_10398_1_1727 e)

private theorem ec99905_10398_1_1742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_458) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_458 ec99905_10398_1_45 (ec99905_10398_1_1465 e) (ec99905_10398_1_1721 e)

private theorem ec99905_10398_1_1743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_458 (ec99905_10398_1_1465 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_458 ec99905_10398_1_45 (ec99905_10398_1_1465 e) (ec99905_10398_1_1721 e)

private theorem ec99905_10398_1_1744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_458) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_458 ec99905_10398_1_45 (ec99905_10398_1_1465 e) (ec99905_10398_1_1721 e)

private theorem ec99905_10398_1_1745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1218) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1218 Bool.false (nat_lit 12799) (ec99905_10398_1_1731 e)

private theorem ec99905_10398_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_443) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_443 ec99905_10398_1_392 (ec99905_10398_1_1464 e) (ec99905_10398_1_1728 e)

private theorem ec99905_10398_1_1747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_443) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_443 ec99905_10398_1_392 (ec99905_10398_1_1464 e) (ec99905_10398_1_1728 e)

private theorem ec99905_10398_1_1748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_443 (ec99905_10398_1_1464 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_443 ec99905_10398_1_392 (ec99905_10398_1_1464 e) (ec99905_10398_1_1728 e)

private theorem ec99905_10398_1_1749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1219) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1219 Bool.false (nat_lit 12799) (ec99905_10398_1_1734 e)

private theorem ec99905_10398_1_1750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_819 e) ec99905_10398_1_940 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) (Nat.add ec99905_10398_1_899 ec99905_10398_1_940) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e) ec99905_10398_1_899 ec99905_10398_1_940 (ec99905_10398_1_1735 e)

private theorem ec99905_10398_1_1751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10398_1_45)) (Nat.mul (nat_lit 256) ec99905_10398_1_892) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1531 e ec99905_10398_1_45 ec99905_10398_1_892 (nat_lit 256) (ec99905_10398_1_1744 e)

private theorem ec99905_10398_1_1752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1308 e) ec99905_10398_1_1117 → @Eq Real (ec99905_10398_1_1118 e) (ec99905_10398_1_1308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_900 ec99905_10398_1_1117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1118 e) (ec99905_10398_1_1308 e) ec99905_10398_1_900 ec99905_10398_1_1117 (ec99905_10398_1_1737 e)

private theorem ec99905_10398_1_1753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_909 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1715 e (ec99905_10398_1_1608 e)

private theorem ec99905_10398_1_1754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_909 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1753 e (ec99905_10398_1_1044 e ec_h0)

private theorem ec99905_10398_1_1755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_426) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_426 ec99905_10398_1_47 (ec99905_10398_1_1461 e) (ec99905_10398_1_1743 e)

private theorem ec99905_10398_1_1756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_426 (ec99905_10398_1_1461 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_426 ec99905_10398_1_47 (ec99905_10398_1_1461 e) (ec99905_10398_1_1743 e)

private theorem ec99905_10398_1_1757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_426) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_426 ec99905_10398_1_47 (ec99905_10398_1_1461 e) (ec99905_10398_1_1743 e)

private theorem ec99905_10398_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_433 ec99905_10398_1_824 → @Eq Real ec99905_10398_1_433 ec99905_10398_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_878 ec99905_10398_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1546 e ec99905_10398_1_392 ec99905_10398_1_433 ec99905_10398_1_878 ec99905_10398_1_824 (ec99905_10398_1_1747 e)

private theorem ec99905_10398_1_1759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_920 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1720 e (ec99905_10398_1_1610 e)

private theorem ec99905_10398_1_1760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_920 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1759 e (ec99905_10398_1_1044 e ec_h0)

private theorem ec99905_10398_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_504 (ec99905_10398_1_1503 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e) (ec99905_10398_1_1736 e)

private theorem ec99905_10398_1_1762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_756 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_504) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e) (ec99905_10398_1_1736 e)

private theorem ec99905_10398_1_1763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_756 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_504) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e) (ec99905_10398_1_1736 e)

private theorem ec99905_10398_1_1764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_976 ec99905_10398_1_934) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) ec99905_10398_1_976 ec99905_10398_1_934 (ec99905_10398_1_1522 e ec99905_10398_1_635 (ec99905_10398_1_491 e) (ec99905_10398_1_1510 e) (ec99905_10398_1_1609 e)) (ec99905_10398_1_1687 e)

private theorem ec99905_10398_1_1765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_948 ec99905_10398_1_971) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1658 e (ec99905_10398_1_1631 e)

private theorem ec99905_10398_1_1766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_424) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_424 ec99905_10398_1_45 (ec99905_10398_1_1460 e) (ec99905_10398_1_1748 e)

private theorem ec99905_10398_1_1767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_424 (ec99905_10398_1_1460 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_424 ec99905_10398_1_45 (ec99905_10398_1_1460 e) (ec99905_10398_1_1748 e)

private theorem ec99905_10398_1_1768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_424) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_424 ec99905_10398_1_45 (ec99905_10398_1_1460 e) (ec99905_10398_1_1748 e)

private theorem ec99905_10398_1_1769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_948 ec99905_10398_1_971) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1765 e (ec99905_10398_1_1224 e)

private theorem ec99905_10398_1_1770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_975 ec99905_10398_1_930) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) ec99905_10398_1_975 ec99905_10398_1_930 (ec99905_10398_1_1540 e ec99905_10398_1_637 (ec99905_10398_1_491 e) (ec99905_10398_1_1511 e) (ec99905_10398_1_1611 e)) (ec99905_10398_1_1691 e)

private theorem ec99905_10398_1_1772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_949 ec99905_10398_1_973) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1661 e (ec99905_10398_1_1633 e)

private theorem ec99905_10398_1_1773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_949 ec99905_10398_1_973) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1772 e (ec99905_10398_1_1224 e)

private theorem ec99905_10398_1_1774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_451 ec99905_10398_1_719 → @LE.le Real Real.instLE ec99905_10398_1_82 ec99905_10398_1_451 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_905 ec99905_10398_1_719) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e ec99905_10398_1_82 ec99905_10398_1_451 ec99905_10398_1_905 ec99905_10398_1_719 (ec99905_10398_1_1751 e)

private theorem ec99905_10398_1_1776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_10398_1_1197) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1197 Bool.false (nat_lit 25599) (ec99905_10398_1_1754 e ec_h0)

private theorem ec99905_10398_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_47) (Nat.mul (nat_lit 1) ec99905_10398_1_858) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1530 e ec99905_10398_1_47 ec99905_10398_1_858 (nat_lit 1) (ec99905_10398_1_1757 e)

private theorem ec99905_10398_1_1778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_429 ec99905_10398_1_702 → @Eq Real ec99905_10398_1_47 ec99905_10398_1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_856 ec99905_10398_1_702) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e ec99905_10398_1_47 ec99905_10398_1_429 ec99905_10398_1_856 ec99905_10398_1_702 (ec99905_10398_1_1755 e)

private theorem ec99905_10398_1_1779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 38399)) ec99905_10398_1_1202) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1202 Bool.false (nat_lit 38399) (ec99905_10398_1_1760 e ec_h0)

private theorem ec99905_10398_1_1780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10398_1_45)) (Nat.mul (nat_lit 256) ec99905_10398_1_860) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1551 e ec99905_10398_1_45 ec99905_10398_1_860 (nat_lit 256) (ec99905_10398_1_1766 e)

private theorem ec99905_10398_1_1781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_395) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_395 ec99905_10398_1_433 (ec99905_10398_1_1455 e) (ec99905_10398_1_1756 e)

private theorem ec99905_10398_1_1782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_395) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_395 ec99905_10398_1_433 (ec99905_10398_1_1455 e) (ec99905_10398_1_1756 e)

private theorem ec99905_10398_1_1783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_395 (ec99905_10398_1_1455 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_395 ec99905_10398_1_433 (ec99905_10398_1_1455 e) (ec99905_10398_1_1756 e)

private theorem ec99905_10398_1_1785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1214) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1214 Bool.false (nat_lit 3199) (ec99905_10398_1_1769 e)

private theorem ec99905_10398_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_525 e) ec99905_10398_1_759 → @Eq Real (ec99905_10398_1_756 e) (ec99905_10398_1_525 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_891 ec99905_10398_1_759) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_756 e) (ec99905_10398_1_525 e) ec99905_10398_1_891 ec99905_10398_1_759 (ec99905_10398_1_1762 e)

private theorem ec99905_10398_1_1787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_399 ec99905_10398_1_47 (ec99905_10398_1_1457 e) (ec99905_10398_1_1767 e)

private theorem ec99905_10398_1_1788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_399 ec99905_10398_1_47 (ec99905_10398_1_1457 e) (ec99905_10398_1_1767 e)

private theorem ec99905_10398_1_1789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_399 (ec99905_10398_1_1457 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_399 ec99905_10398_1_47 (ec99905_10398_1_1457 e) (ec99905_10398_1_1767 e)

private theorem ec99905_10398_1_1790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1215) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1215 Bool.false (nat_lit 3199) (ec99905_10398_1_1773 e)

private theorem ec99905_10398_1_1791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add ec99905_10398_1_1119 ec99905_10398_1_1318) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1646 e ec_h0 (ec99905_10398_1_1676 e)

private theorem ec99905_10398_1_1792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_45 ec99905_10398_1_888 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_90 ec99905_10398_1_45) (Nat.add ec99905_10398_1_889 ec99905_10398_1_888) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e ec99905_10398_1_90 ec99905_10398_1_45 ec99905_10398_1_889 ec99905_10398_1_888 (ec99905_10398_1_1777 e)

private theorem ec99905_10398_1_1793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1211 ec99905_10398_1_1307) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1211 ec99905_10398_1_1307 Bool.false Bool.false (ec99905_10398_1_1776 e ec_h0)

private theorem ec99905_10398_1_1794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_983 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_453) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e) (ec99905_10398_1_1761 e)

private theorem ec99905_10398_1_1795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_983 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_453) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e) (ec99905_10398_1_1761 e)

private theorem ec99905_10398_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_453 (ec99905_10398_1_1498 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e) (ec99905_10398_1_1761 e)

private theorem ec99905_10398_1_1797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_976 ec99905_10398_1_934) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1764 e (ec99905_10398_1_1599 e ec_h0)

private theorem ec99905_10398_1_1798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_868 e) (ec99905_10398_1_661 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_918 ec99905_10398_1_978) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1725 e (ec99905_10398_1_1581 e (nat_lit 7) (ec99905_10398_1_1614 e))

private theorem ec99905_10398_1_1799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1213 ec99905_10398_1_1304) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1213 ec99905_10398_1_1304 Bool.false Bool.false (ec99905_10398_1_1779 e ec_h0)

private theorem ec99905_10398_1_1800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_451 ec99905_10398_1_727 → @LE.le Real Real.instLE ec99905_10398_1_82 ec99905_10398_1_451 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_877 ec99905_10398_1_727) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e ec99905_10398_1_82 ec99905_10398_1_451 ec99905_10398_1_877 ec99905_10398_1_727 (ec99905_10398_1_1780 e)

private theorem ec99905_10398_1_1801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_137 e) ec99905_10398_1_979 → @LE.le Real Real.instLE ec99905_10398_1_433 (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_840 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e ec99905_10398_1_433 (ec99905_10398_1_137 e) ec99905_10398_1_840 ec99905_10398_1_979 (ec99905_10398_1_1781 e)

private theorem ec99905_10398_1_1802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_975 ec99905_10398_1_930) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1770 e (ec99905_10398_1_1599 e ec_h0)

private theorem ec99905_10398_1_1803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_383 ec99905_10398_1_46 (ec99905_10398_1_1452 e) (ec99905_10398_1_1783 e)

private theorem ec99905_10398_1_1805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_383 (ec99905_10398_1_1452 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_383 ec99905_10398_1_46 (ec99905_10398_1_1452 e) (ec99905_10398_1_1783 e)

private theorem ec99905_10398_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_47) (Nat.mul (nat_lit 1) ec99905_10398_1_848) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e ec99905_10398_1_47 ec99905_10398_1_848 (nat_lit 1) (ec99905_10398_1_1787 e)

private theorem ec99905_10398_1_1807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_918 ec99905_10398_1_978) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1798 e (ec99905_10398_1_221 e (ec99905_10398_1_748 e) (ec99905_10398_1_489 e) (ec99905_10398_1_868 e) (ec99905_10398_1_661 e) (ec99905_10398_1_884 e) (ec99905_10398_1_175 e (nat_lit 7) (ec99905_10398_1_440 e) (ec99905_10398_1_643 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_643 e))) (ec99905_10398_1_1122 e))

private theorem ec99905_10398_1_1808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_429 ec99905_10398_1_699 → @Eq Real ec99905_10398_1_47 ec99905_10398_1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_842 ec99905_10398_1_699) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e ec99905_10398_1_47 ec99905_10398_1_429 ec99905_10398_1_842 ec99905_10398_1_699 (ec99905_10398_1_1788 e)

private theorem ec99905_10398_1_1809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_382 ec99905_10398_1_433 (ec99905_10398_1_1451 e) (ec99905_10398_1_1789 e)

private theorem ec99905_10398_1_1810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_382 (ec99905_10398_1_1451 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_382 ec99905_10398_1_433 (ec99905_10398_1_1451 e) (ec99905_10398_1_1789 e)

private theorem ec99905_10398_1_1811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_382 ec99905_10398_1_433 (ec99905_10398_1_1451 e) (ec99905_10398_1_1789 e)

private theorem ec99905_10398_1_1812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1201) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1201 Bool.false (nat_lit 3199) (ec99905_10398_1_1797 e ec_h0)

private theorem ec99905_10398_1_1813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_756 e) ec99905_10398_1_883 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_983 e) (ec99905_10398_1_756 e)) (Nat.add ec99905_10398_1_861 ec99905_10398_1_883) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_983 e) (ec99905_10398_1_756 e) ec99905_10398_1_861 ec99905_10398_1_883 (ec99905_10398_1_1794 e)

private theorem ec99905_10398_1_1814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_815 e) ec99905_10398_1_958 → @Eq Real (ec99905_10398_1_983 e) (ec99905_10398_1_815 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_862 ec99905_10398_1_958) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_983 e) (ec99905_10398_1_815 e) ec99905_10398_1_862 ec99905_10398_1_958 (ec99905_10398_1_1795 e)

private theorem ec99905_10398_1_1815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1203) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1203 Bool.false (nat_lit 3199) (ec99905_10398_1_1802 e ec_h0)

private theorem ec99905_10398_1_1816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_931 ec99905_10398_1_951) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1696 e (ec99905_10398_1_1644 e)

private theorem ec99905_10398_1_1817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_45 ec99905_10398_1_865 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_90 ec99905_10398_1_45) (Nat.add ec99905_10398_1_864 ec99905_10398_1_865) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e ec99905_10398_1_90 ec99905_10398_1_45 ec99905_10398_1_864 ec99905_10398_1_865 (ec99905_10398_1_1806 e)

private theorem ec99905_10398_1_1818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_294 ec99905_10398_1_1140 → @Eq Real ec99905_10398_1_46 ec99905_10398_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_821 ec99905_10398_1_1140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e ec99905_10398_1_46 ec99905_10398_1_294 ec99905_10398_1_821 ec99905_10398_1_1140 (ec99905_10398_1_1803 e)

private theorem ec99905_10398_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1025 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_431) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e) (ec99905_10398_1_1796 e)

private theorem ec99905_10398_1_1820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1025 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_431) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e) (ec99905_10398_1_1796 e)

private theorem ec99905_10398_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_431 (ec99905_10398_1_1492 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e) (ec99905_10398_1_1796 e)

private theorem ec99905_10398_1_1822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_343 (ec99905_10398_1_1420 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_343 (ec99905_10398_1_1076 e) (ec99905_10398_1_1420 e) (ec99905_10398_1_1805 e)

private theorem ec99905_10398_1_1823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_343) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_343 (ec99905_10398_1_1076 e) (ec99905_10398_1_1420 e) (ec99905_10398_1_1805 e)

private theorem ec99905_10398_1_1824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1076 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_343) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_343 (ec99905_10398_1_1076 e) (ec99905_10398_1_1420 e) (ec99905_10398_1_1805 e)

private theorem ec99905_10398_1_1825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1189) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1189 Bool.false (nat_lit 63) (ec99905_10398_1_1807 e)

private theorem ec99905_10398_1_1826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_932 ec99905_10398_1_950) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1698 e (ec99905_10398_1_1648 e)

private theorem ec99905_10398_1_1827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_137 e) ec99905_10398_1_982 → @LE.le Real Real.instLE ec99905_10398_1_433 (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_825 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e ec99905_10398_1_433 (ec99905_10398_1_137 e) ec99905_10398_1_825 ec99905_10398_1_982 (ec99905_10398_1_1809 e)

private theorem ec99905_10398_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_363 (ec99905_10398_1_1446 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_363 ec99905_10398_1_46 (ec99905_10398_1_1446 e) (ec99905_10398_1_1810 e)

private theorem ec99905_10398_1_1830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_363 ec99905_10398_1_46 (ec99905_10398_1_1446 e) (ec99905_10398_1_1810 e)

private theorem ec99905_10398_1_1831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1388 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1209 ec99905_10398_1_1388) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1209 ec99905_10398_1_1388 Bool.false Bool.true (ec99905_10398_1_1815 e ec_h0)

private theorem ec99905_10398_1_1832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_10398_1_591 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_452 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) (Nat.add ec99905_10398_1_1119 ec99905_10398_1_1318) (ec99905_10398_1_591 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_452 e)) (ec99905_10398_1_365 ec99905_10398_1_79) (Nat.mul (nat_lit 2) ec99905_10398_1_402) (ec99905_10398_1_1269 e ec99905_10398_1_79 (ec99905_10398_1_591 e) (ec99905_10398_1_650 e) (ec99905_10398_1_1556 e)) (ec99905_10398_1_1274 e (ec99905_10398_1_452 e) ec99905_10398_1_402 (nat_lit 2) (ec99905_10398_1_1267 e ec99905_10398_1_24 (ec99905_10398_1_452 e) ec99905_10398_1_249 (ec99905_10398_1_1564 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1791 e ec_h0)

private theorem ec99905_10398_1_1833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_308) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_308 (ec99905_10398_1_609 e) (ec99905_10398_1_1390 e) (ec99905_10398_1_1822 e)

private theorem ec99905_10398_1_1834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_609 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_308) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_308 (ec99905_10398_1_609 e) (ec99905_10398_1_1390 e) (ec99905_10398_1_1822 e)

private theorem ec99905_10398_1_1835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_308 (ec99905_10398_1_1390 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_308 (ec99905_10398_1_609 e) (ec99905_10398_1_1390 e) (ec99905_10398_1_1822 e)

private theorem ec99905_10398_1_1836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_10398_1_433 (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_840 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1801 e (ec99905_10398_1_1608 e)

private theorem ec99905_10398_1_1837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_840 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1836 e (ec99905_10398_1_773 e ec_h0)

private theorem ec99905_10398_1_1838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_294 ec99905_10398_1_1129 → @Eq Real ec99905_10398_1_46 ec99905_10398_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_818 ec99905_10398_1_1129) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e ec99905_10398_1_46 ec99905_10398_1_294 ec99905_10398_1_818 ec99905_10398_1_1129 (ec99905_10398_1_1830 e)

private theorem ec99905_10398_1_1839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1051 e) ec99905_10398_1_1170 → @Eq Real (ec99905_10398_1_1025 e) (ec99905_10398_1_1051 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_847 ec99905_10398_1_1170) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1025 e) (ec99905_10398_1_1051 e) ec99905_10398_1_847 ec99905_10398_1_1170 (ec99905_10398_1_1819 e)

private theorem ec99905_10398_1_1840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1339 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1204 ec99905_10398_1_1339) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1204 ec99905_10398_1_1339 Bool.false Bool.true (ec99905_10398_1_1825 e)

private theorem ec99905_10398_1_1841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1076 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_313) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_313 (ec99905_10398_1_1076 e) (ec99905_10398_1_1409 e) (ec99905_10398_1_1829 e)

private theorem ec99905_10398_1_1842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_313) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_313 (ec99905_10398_1_1076 e) (ec99905_10398_1_1409 e) (ec99905_10398_1_1829 e)

private theorem ec99905_10398_1_1843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_313 (ec99905_10398_1_1409 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_313 (ec99905_10398_1_1076 e) (ec99905_10398_1_1409 e) (ec99905_10398_1_1829 e)

private theorem ec99905_10398_1_1844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1067 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e) (ec99905_10398_1_1821 e)

private theorem ec99905_10398_1_1845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_394 (ec99905_10398_1_1478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e) (ec99905_10398_1_1821 e)

private theorem ec99905_10398_1_1846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1067 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e) (ec99905_10398_1_1821 e)

private theorem ec99905_10398_1_1847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) ec99905_10398_1_1033 → @LE.le Real Real.instLE (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_802 ec99905_10398_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) ec99905_10398_1_802 ec99905_10398_1_1033 (ec99905_10398_1_1834 e)

private theorem ec99905_10398_1_1848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1076 e) ec99905_10398_1_813 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e)) (Nat.add ec99905_10398_1_796 ec99905_10398_1_813) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e) ec99905_10398_1_796 ec99905_10398_1_813 (ec99905_10398_1_1833 e)

private theorem ec99905_10398_1_1849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 614399)) ec99905_10398_1_1172) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1172 Bool.false (nat_lit 614399) (ec99905_10398_1_1837 e ec_h0)

private theorem ec99905_10398_1_1850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_258 (ec99905_10398_1_1198 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_258 (ec99905_10398_1_1191 e) (ec99905_10398_1_1198 e) (ec99905_10398_1_1835 e)

private theorem ec99905_10398_1_1851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1191 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_258 (ec99905_10398_1_1191 e) (ec99905_10398_1_1198 e) (ec99905_10398_1_1835 e)

private theorem ec99905_10398_1_1852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_1191 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_258 (ec99905_10398_1_1191 e) (ec99905_10398_1_1198 e) (ec99905_10398_1_1835 e)

private theorem ec99905_10398_1_1853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) (ec99905_10398_1_502 e)) (Nat.add ec99905_10398_1_921 ec99905_10398_1_936) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1716 e (ec99905_10398_1_1666 e)

private theorem ec99905_10398_1_1854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_256 (ec99905_10398_1_609 e) (ec99905_10398_1_1371 e) (ec99905_10398_1_1843 e)

private theorem ec99905_10398_1_1855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_256 (ec99905_10398_1_1371 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_256 (ec99905_10398_1_609 e) (ec99905_10398_1_1371 e) (ec99905_10398_1_1843 e)

private theorem ec99905_10398_1_1856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_609 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_256 (ec99905_10398_1_609 e) (ec99905_10398_1_1371 e) (ec99905_10398_1_1843 e)

private theorem ec99905_10398_1_1857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) ec99905_10398_1_1042 → @LE.le Real Real.instLE (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_798 ec99905_10398_1_1042) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) ec99905_10398_1_798 ec99905_10398_1_1042 (ec99905_10398_1_1841 e)

private theorem ec99905_10398_1_1858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_10398_1_433 (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_825 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1827 e (ec99905_10398_1_1610 e)

private theorem ec99905_10398_1_1859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_825 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1858 e (ec99905_10398_1_773 e ec_h0)

private theorem ec99905_10398_1_1860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1025 e) ec99905_10398_1_844 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1067 e) (ec99905_10398_1_1025 e)) (Nat.add ec99905_10398_1_831 ec99905_10398_1_844) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_1067 e) (ec99905_10398_1_1025 e) ec99905_10398_1_831 ec99905_10398_1_844 (ec99905_10398_1_1846 e)

private theorem ec99905_10398_1_1861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1146 e) ec99905_10398_1_1135 → @Eq Real (ec99905_10398_1_1067 e) (ec99905_10398_1_1146 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_822 ec99905_10398_1_1135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1067 e) (ec99905_10398_1_1146 e) ec99905_10398_1_822 ec99905_10398_1_1135 (ec99905_10398_1_1844 e)

private theorem ec99905_10398_1_1862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_655 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_189 (ec99905_10398_1_655 e) (ec99905_10398_1_1056 e) (ec99905_10398_1_1850 e)

private theorem ec99905_10398_1_1863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_189 (ec99905_10398_1_655 e) (ec99905_10398_1_1056 e) (ec99905_10398_1_1850 e)

private theorem ec99905_10398_1_1864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_189 (ec99905_10398_1_1056 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_189 (ec99905_10398_1_655 e) (ec99905_10398_1_1056 e) (ec99905_10398_1_1850 e)

private theorem ec99905_10398_1_1865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_738 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1180 ec99905_10398_1_738) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1180 ec99905_10398_1_738 Bool.false Bool.true (ec99905_10398_1_1849 e ec_h0)

private theorem ec99905_10398_1_1866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1268 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e) (ec99905_10398_1_1845 e)

private theorem ec99905_10398_1_1867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1268 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e) (ec99905_10398_1_1845 e)

private theorem ec99905_10398_1_1868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_371 (ec99905_10398_1_1448 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e) (ec99905_10398_1_1845 e)

private theorem ec99905_10398_1_1869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1178 e) ec99905_10398_1_1090 → @LE.le Real Real.instLE (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_784 ec99905_10398_1_1090) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) ec99905_10398_1_784 ec99905_10398_1_1090 (ec99905_10398_1_1851 e)

private theorem ec99905_10398_1_1870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) (Nat.add ec99905_10398_1_899 ec99905_10398_1_940) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1750 e (ec99905_10398_1_1650 e)

private theorem ec99905_10398_1_1871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_868 e) (ec99905_10398_1_604 e)) (Nat.add ec99905_10398_1_912 ec99905_10398_1_926) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1724 e (ec99905_10398_1_1679 e)

private theorem ec99905_10398_1_1872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) ec99905_10398_1_1036 → @LT.lt Real Real.instLT (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_779 ec99905_10398_1_1036) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1545 e (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) ec99905_10398_1_779 ec99905_10398_1_1036 (ec99905_10398_1_1856 e)

private theorem ec99905_10398_1_1873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1076 e) ec99905_10398_1_795 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e)) (Nat.add ec99905_10398_1_782 ec99905_10398_1_795) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e) ec99905_10398_1_782 ec99905_10398_1_795 (ec99905_10398_1_1854 e)

private theorem ec99905_10398_1_1874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_202 (ec99905_10398_1_1155 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_202 (ec99905_10398_1_1191 e) (ec99905_10398_1_1155 e) (ec99905_10398_1_1855 e)

private theorem ec99905_10398_1_1875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1191 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_202 (ec99905_10398_1_1191 e) (ec99905_10398_1_1155 e) (ec99905_10398_1_1855 e)

private theorem ec99905_10398_1_1876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_1191 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_202 (ec99905_10398_1_1191 e) (ec99905_10398_1_1155 e) (ec99905_10398_1_1855 e)

private theorem ec99905_10398_1_1877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 601599)) ec99905_10398_1_1168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1168 Bool.false (nat_lit 601599) (ec99905_10398_1_1859 e ec_h0)

private theorem ec99905_10398_1_1878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_10398_1_452 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec99905_10398_1_591 e) (ec99905_10398_1_452 e) (ec99905_10398_1_1612 e) (ec99905_10398_1_1832 e ec_h0)

private theorem ec99905_10398_1_1879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_96 (ec99905_10398_1_897 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_96 (ec99905_10398_1_488 e) (ec99905_10398_1_897 e) (ec99905_10398_1_1864 e)

private theorem ec99905_10398_1_1880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_488 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_96 (ec99905_10398_1_488 e) (ec99905_10398_1_897 e) (ec99905_10398_1_1864 e)

private theorem ec99905_10398_1_1882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) (Nat.add ec99905_10398_1_907 ec99905_10398_1_937) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1741 e (ec99905_10398_1_1672 e)

private theorem ec99905_10398_1_1883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_460 ec99905_10398_1_717 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_655 e) ec99905_10398_1_460) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e (ec99905_10398_1_655 e) ec99905_10398_1_460 ec99905_10398_1_769 ec99905_10398_1_717 (ec99905_10398_1_1863 e)

private theorem ec99905_10398_1_1884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add ec99905_10398_1_336 ec99905_10398_1_758) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1703 e ec_h0 (ec99905_10398_1_1702 e)

private theorem ec99905_10398_1_1885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_628 e) ec99905_10398_1_1173 → @Eq Real (ec99905_10398_1_655 e) (ec99905_10398_1_628 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_764 ec99905_10398_1_1173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_655 e) (ec99905_10398_1_628 e) ec99905_10398_1_764 ec99905_10398_1_1173 (ec99905_10398_1_1862 e)

private theorem ec99905_10398_1_1887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1293 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_353) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e) (ec99905_10398_1_1868 e)

private theorem ec99905_10398_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_353 (ec99905_10398_1_1347 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e) (ec99905_10398_1_1868 e)

private theorem ec99905_10398_1_1889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1293 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_353) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e) (ec99905_10398_1_1868 e)

private theorem ec99905_10398_1_1890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_101 (ec99905_10398_1_809 e) (ec99905_10398_1_911 e) (ec99905_10398_1_1874 e)

private theorem ec99905_10398_1_1891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_809 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_101 (ec99905_10398_1_809 e) (ec99905_10398_1_911 e) (ec99905_10398_1_1874 e)

private theorem ec99905_10398_1_1892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_101 (ec99905_10398_1_911 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_101 (ec99905_10398_1_809 e) (ec99905_10398_1_911 e) (ec99905_10398_1_1874 e)

private theorem ec99905_10398_1_1893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1259 e) ec99905_10398_1_1167 → @Eq Real (ec99905_10398_1_1268 e) (ec99905_10398_1_1259 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_810 ec99905_10398_1_1167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1268 e) (ec99905_10398_1_1259 e) ec99905_10398_1_810 ec99905_10398_1_1167 (ec99905_10398_1_1867 e)

private theorem ec99905_10398_1_1895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1174 ec99905_10398_1_742) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1174 ec99905_10398_1_742 Bool.false Bool.true (ec99905_10398_1_1877 e ec_h0)

private theorem ec99905_10398_1_1896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1178 e) ec99905_10398_1_1071 → @LE.le Real Real.instLE (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_762 ec99905_10398_1_1071) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) ec99905_10398_1_762 ec99905_10398_1_1071 (ec99905_10398_1_1875 e)

private theorem ec99905_10398_1_1897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_434 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_65 (ec99905_10398_1_434 e) ec99905_10398_1_634 (ec99905_10398_1_1879 e)

private theorem ec99905_10398_1_1898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_65 ec99905_10398_1_634 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_65 (ec99905_10398_1_434 e) ec99905_10398_1_634 (ec99905_10398_1_1879 e)

private theorem ec99905_10398_1_1899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_434 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_65 (ec99905_10398_1_434 e) ec99905_10398_1_634 (ec99905_10398_1_1879 e)

private theorem ec99905_10398_1_1902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_75 ec99905_10398_1_638 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_75 (ec99905_10398_1_488 e) ec99905_10398_1_638 (ec99905_10398_1_1892 e)

private theorem ec99905_10398_1_1903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_488 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_75 (ec99905_10398_1_488 e) ec99905_10398_1_638 (ec99905_10398_1_1892 e)

private theorem ec99905_10398_1_1904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_460 ec99905_10398_1_723 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) (Nat.add ec99905_10398_1_743 ec99905_10398_1_723) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e (ec99905_10398_1_809 e) ec99905_10398_1_460 ec99905_10398_1_743 ec99905_10398_1_723 (ec99905_10398_1_1890 e)

private theorem ec99905_10398_1_1905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) ec99905_10398_1_1166 → @Eq Real (ec99905_10398_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_744 ec99905_10398_1_1166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) ec99905_10398_1_744 ec99905_10398_1_1166 (ec99905_10398_1_1891 e)

private theorem ec99905_10398_1_1906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_18 ec99905_10398_1_429 ec99905_10398_1_262 (ec99905_10398_1_1898 e)

private theorem ec99905_10398_1_1907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_18 ec99905_10398_1_429 ec99905_10398_1_262 (ec99905_10398_1_1898 e)

private theorem ec99905_10398_1_1908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_18 ec99905_10398_1_262 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_18 ec99905_10398_1_429 ec99905_10398_1_262 (ec99905_10398_1_1898 e)

private theorem ec99905_10398_1_1909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_143 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_334) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_334 (ec99905_10398_1_143 e) (ec99905_10398_1_1324 e) (ec99905_10398_1_1888 e)

private theorem ec99905_10398_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_334 (ec99905_10398_1_1324 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_334 (ec99905_10398_1_143 e) (ec99905_10398_1_1324 e) (ec99905_10398_1_1888 e)

private theorem ec99905_10398_1_1912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_463 ec99905_10398_1_725 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) (Nat.add ec99905_10398_1_733 ec99905_10398_1_725) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e (ec99905_10398_1_434 e) ec99905_10398_1_463 ec99905_10398_1_733 ec99905_10398_1_725 (ec99905_10398_1_1899 e)

private theorem ec99905_10398_1_1913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_488 e) ec99905_10398_1_747 → @Eq Real (ec99905_10398_1_434 e) (ec99905_10398_1_488 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_724 ec99905_10398_1_747) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_434 e) (ec99905_10398_1_488 e) ec99905_10398_1_724 ec99905_10398_1_747 (ec99905_10398_1_1897 e)

private theorem ec99905_10398_1_1915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1268 e) ec99905_10398_1_811 → @Eq Real (ec99905_10398_1_1293 e) (ec99905_10398_1_1268 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_800 ec99905_10398_1_811) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1293 e) (ec99905_10398_1_1268 e) ec99905_10398_1_800 ec99905_10398_1_811 (ec99905_10398_1_1889 e)

private theorem ec99905_10398_1_1916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_983 e) (ec99905_10398_1_815 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_862 ec99905_10398_1_958) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1814 e (ec99905_10398_1_1628 e)

private theorem ec99905_10398_1_1917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_217 (ec99905_10398_1_1423 e) ec99905_10398_1_879 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1268 e) (nat_lit 0) ec99905_10398_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_10398_1_1432 e)) (ec99905_10398_1_1430 e (nat_lit 1) (ec99905_10398_1_1268 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1582 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1884 e ec_h0)

private theorem ec99905_10398_1_1918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_4 ec99905_10398_1_429 ec99905_10398_1_286 (ec99905_10398_1_1902 e)

private theorem ec99905_10398_1_1919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_4 ec99905_10398_1_429 ec99905_10398_1_286 (ec99905_10398_1_1902 e)

private theorem ec99905_10398_1_1920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_4 ec99905_10398_1_286 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_4 ec99905_10398_1_429 ec99905_10398_1_286 (ec99905_10398_1_1902 e)

private theorem ec99905_10398_1_1921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_463 ec99905_10398_1_715 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) (Nat.add ec99905_10398_1_714 ec99905_10398_1_715) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e (ec99905_10398_1_488 e) ec99905_10398_1_463 ec99905_10398_1_714 ec99905_10398_1_715 (ec99905_10398_1_1903 e)

private theorem ec99905_10398_1_1923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_10398_1_1268 e) (ec99905_10398_1_1293 e) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1293 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1268 e) (ec99905_10398_1_1293 e) (ec99905_10398_1_1917 e ec_h0)

private theorem ec99905_10398_1_1924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_862 ec99905_10398_1_958) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1916 e (ec99905_10398_1_507 e (ec99905_10398_1_748 e) (ec99905_10398_1_489 e) (ec99905_10398_1_983 e) (ec99905_10398_1_815 e) (ec99905_10398_1_986 e) (ec99905_10398_1_510 e (nat_lit 7) (ec99905_10398_1_440 e) (ec99905_10398_1_799 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_799 e))) (ec99905_10398_1_1122 e))

private theorem ec99905_10398_1_1925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264670000)) (ec99905_10398_1_1908 e)

private theorem ec99905_10398_1_1926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264670000)) (ec99905_10398_1_1908 e)

private theorem ec99905_10398_1_1927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_429) (Nat.mul (nat_lit 1) ec99905_10398_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1552 e (nat_lit 1) (ec99905_10398_1_1906 e)

private theorem ec99905_10398_1_1928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_429)) (Nat.mul (nat_lit 100) ec99905_10398_1_703) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1531 e ec99905_10398_1_429 ec99905_10398_1_703 (nat_lit 100) (ec99905_10398_1_1907 e)

private theorem ec99905_10398_1_1929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_10398_1_429) (Nat.mul (nat_lit 406) ec99905_10398_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1552 e (nat_lit 406) (ec99905_10398_1_1906 e)

private theorem ec99905_10398_1_1930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10398_1_429) (Nat.mul (nat_lit 6) ec99905_10398_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1552 e (nat_lit 6) (ec99905_10398_1_1906 e)

private theorem ec99905_10398_1_1931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1293 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1923 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_10398_1_1293 e) (ec99905_10398_1_1268 e) (ec99905_10398_1_1281 e))

private theorem ec99905_10398_1_1932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_10398_1_143 e)) (Nat.mul (nat_lit 5) ec99905_10398_1_787) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_143 e) ec99905_10398_1_787 (nat_lit 5) (ec99905_10398_1_1909 e)

private theorem ec99905_10398_1_1933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1293 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1293 e) (ec99905_10398_1_1931 e ec_h0)

private theorem ec99905_10398_1_1935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_238) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_238 (ec99905_10398_1_1068 e) (ec99905_10398_1_1125 e) (ec99905_10398_1_1910 e)

private theorem ec99905_10398_1_1936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1068 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_238) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_238 (ec99905_10398_1_1068 e) (ec99905_10398_1_1125 e) (ec99905_10398_1_1910 e)

private theorem ec99905_10398_1_1937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_238 (ec99905_10398_1_1125 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_238 (ec99905_10398_1_1068 e) (ec99905_10398_1_1125 e) (ec99905_10398_1_1910 e)

private theorem ec99905_10398_1_1938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259498800)) (ec99905_10398_1_1920 e)

private theorem ec99905_10398_1_1939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259498800)) (ec99905_10398_1_1920 e)

private theorem ec99905_10398_1_1940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1063 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1276 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec99905_10398_1_1063 e) (ec99905_10398_1_1276 e) h (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_1060 e)).1 (ec99905_10398_1_1933 e ec_h0)

private theorem ec99905_10398_1_1941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10398_1_429) (Nat.mul (nat_lit 6) ec99905_10398_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1555 e (nat_lit 6) (ec99905_10398_1_1918 e)

private theorem ec99905_10398_1_1942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_429)) (Nat.mul (nat_lit 100) ec99905_10398_1_711) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1551 e ec99905_10398_1_429 ec99905_10398_1_711 (nat_lit 100) (ec99905_10398_1_1919 e)

private theorem ec99905_10398_1_1943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_10398_1_429) (Nat.mul (nat_lit 406) ec99905_10398_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1555 e (nat_lit 406) (ec99905_10398_1_1918 e)

private theorem ec99905_10398_1_1944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_429) (Nat.mul (nat_lit 1) ec99905_10398_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1555 e (nat_lit 1) (ec99905_10398_1_1918 e)

private theorem ec99905_10398_1_1945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_10398_1_86) (Nat.mul (nat_lit 70) ec99905_10398_1_692) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1530 e ec99905_10398_1_86 ec99905_10398_1_692 (nat_lit 70) (ec99905_10398_1_1926 e)

private theorem ec99905_10398_1_1946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_86)) (Nat.mul (nat_lit 100) ec99905_10398_1_687) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1531 e ec99905_10398_1_86 ec99905_10398_1_687 (nat_lit 100) (ec99905_10398_1_1925 e)

private theorem ec99905_10398_1_1947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_522 e) (ec99905_10398_1_301 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_903 ec99905_10398_1_927) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1740 e (ec99905_10398_1_1718 e)

private theorem ec99905_10398_1_1948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_903 ec99905_10398_1_927) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1947 e (ec99905_10398_1_409 e)

private theorem ec99905_10398_1_1949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_152 ec99905_10398_1_707 → @LT.lt Real Real.instLT ec99905_10398_1_439 ec99905_10398_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_718 ec99905_10398_1_707) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1532 e ec99905_10398_1_439 ec99905_10398_1_152 ec99905_10398_1_718 ec99905_10398_1_707 (ec99905_10398_1_1928 e)

private theorem ec99905_10398_1_1950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1169 Bool.false (nat_lit 63) (ec99905_10398_1_1924 e)

private theorem ec99905_10398_1_1951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_86)) (Nat.mul (nat_lit 100) ec99905_10398_1_691) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1551 e ec99905_10398_1_86 ec99905_10398_1_691 (nat_lit 100) (ec99905_10398_1_1939 e)

private theorem ec99905_10398_1_1952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_10398_1_86) (Nat.mul (nat_lit 70) ec99905_10398_1_685) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e ec99905_10398_1_86 ec99905_10398_1_685 (nat_lit 70) (ec99905_10398_1_1938 e)

private theorem ec99905_10398_1_1953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_188 (ec99905_10398_1_1020 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_188 (ec99905_10398_1_481 e) (ec99905_10398_1_1020 e) (ec99905_10398_1_1937 e)

private theorem ec99905_10398_1_1955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_188 (ec99905_10398_1_481 e) (ec99905_10398_1_1020 e) (ec99905_10398_1_1937 e)

private theorem ec99905_10398_1_1956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_152 ec99905_10398_1_701 → @LT.lt Real Real.instLT ec99905_10398_1_439 ec99905_10398_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_730 ec99905_10398_1_701) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1545 e ec99905_10398_1_439 ec99905_10398_1_152 ec99905_10398_1_730 ec99905_10398_1_701 (ec99905_10398_1_1942 e)

private theorem ec99905_10398_1_1957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add (nat_lit 0) ec99905_10398_1_692) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1532 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1525 e)) (ec99905_10398_1_1926 e)

private theorem ec99905_10398_1_1958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add (nat_lit 0) ec99905_10398_1_692) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1957 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_10398_1_1959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1293 e) ec99905_10398_1_792 → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (ec99905_10398_1_1293 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_767 ec99905_10398_1_792) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_1567 e) (ec99905_10398_1_1068 e) (ec99905_10398_1_1293 e) ec99905_10398_1_767 ec99905_10398_1_792 (ec99905_10398_1_1936 e)

private theorem ec99905_10398_1_1960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_392 ec99905_10398_1_902 → @Eq Real ec99905_10398_1_392 ec99905_10398_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_709 ec99905_10398_1_902) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1528 e ec99905_10398_1_146 ec99905_10398_1_392 ec99905_10398_1_709 ec99905_10398_1_902 (ec99905_10398_1_1946 e)

private theorem ec99905_10398_1_1961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1163) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1163 Bool.false (nat_lit 12799) (ec99905_10398_1_1948 e)

private theorem ec99905_10398_1_1962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1175 ec99905_10398_1_1115) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1175 ec99905_10398_1_1115 Bool.false Bool.false (ec99905_10398_1_1950 e)

private theorem ec99905_10398_1_1963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add (nat_lit 0) ec99905_10398_1_685) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1545 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1538 e)) (ec99905_10398_1_1938 e)

private theorem ec99905_10398_1_1964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add (nat_lit 0) ec99905_10398_1_685) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1963 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_10398_1_1965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_964 ec99905_10398_1_780) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1634 e (ec99905_10398_1_1852 e)

private theorem ec99905_10398_1_1966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_392 ec99905_10398_1_881 → @Eq Real ec99905_10398_1_392 ec99905_10398_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_705 ec99905_10398_1_881) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1546 e ec99905_10398_1_146 ec99905_10398_1_392 ec99905_10398_1_705 ec99905_10398_1_881 (ec99905_10398_1_1951 e)

private theorem ec99905_10398_1_1967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 61354109)) ec99905_10398_1_698) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_698 Bool.true (nat_lit 61354109) (ec99905_10398_1_1958 e)

private theorem ec99905_10398_1_1968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_10398_1_481 e)) (Nat.mul (nat_lit 5) ec99905_10398_1_752) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_481 e) ec99905_10398_1_752 (nat_lit 5) (ec99905_10398_1_1955 e)

private theorem ec99905_10398_1_1969 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_113) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_113 (ec99905_10398_1_88 e) (ec99905_10398_1_943 e) (ec99905_10398_1_1953 e)

private theorem ec99905_10398_1_1971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_113 (ec99905_10398_1_943 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_113 (ec99905_10398_1_88 e) (ec99905_10398_1_943 e) (ec99905_10398_1_1953 e)

private theorem ec99905_10398_1_1973 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1171 ec99905_10398_1_1225) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1171 ec99905_10398_1_1225 Bool.false Bool.false (ec99905_10398_1_1961 e)

private theorem ec99905_10398_1_1974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 60074109)) ec99905_10398_1_706) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_706 Bool.true (nat_lit 60074109) (ec99905_10398_1_1964 e)

private theorem ec99905_10398_1_1975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e))) (Nat.mul (nat_lit 64) ec99905_10398_1_947) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 94447329657392904297472) ec99905_10398_1_654 (Nat.add (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 64) ec99905_10398_1_947) ec99905_10398_1_757)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) s → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) ec99905_10398_1_757 (Nat.mul (nat_lit 64) ec99905_10398_1_947) (ec99905_10398_1_1935 e)

private theorem ec99905_10398_1_1976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_964 ec99905_10398_1_780) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1965 e (ec99905_10398_1_1585 e)

private theorem ec99905_10398_1_1977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_10398_1_88 e)) (Nat.mul (nat_lit 5) ec99905_10398_1_721) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_88 e) ec99905_10398_1_721 (nat_lit 5) (ec99905_10398_1_1969 e)

private theorem ec99905_10398_1_1978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_68 (ec99905_10398_1_740 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_68 ec99905_10398_1_396 (ec99905_10398_1_740 e) (ec99905_10398_1_1971 e)

private theorem ec99905_10398_1_1979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) ec99905_10398_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_68 ec99905_10398_1_396 (ec99905_10398_1_740 e) (ec99905_10398_1_1971 e)

private theorem ec99905_10398_1_1980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_68 ec99905_10398_1_396 (ec99905_10398_1_740 e) (ec99905_10398_1_1971 e)

private theorem ec99905_10398_1_1983 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_965 ec99905_10398_1_765) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1638 e (ec99905_10398_1_1876 e)

private theorem ec99905_10398_1_1987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_433 ec99905_10398_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_901 ec99905_10398_1_838) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1739 e (ec99905_10398_1_1782 e)

private theorem ec99905_10398_1_1988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_901 ec99905_10398_1_838) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1987 e ec99905_10398_1_417

private theorem ec99905_10398_1_1989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1142) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1142 Bool.false (nat_lit 12799) (ec99905_10398_1_1976 e)

private theorem ec99905_10398_1_1991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_41 ec99905_10398_1_265 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_41 (ec99905_10398_1_592 e) ec99905_10398_1_265 (ec99905_10398_1_1978 e)

private theorem ec99905_10398_1_1992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_41 (ec99905_10398_1_592 e) ec99905_10398_1_265 (ec99905_10398_1_1978 e)

private theorem ec99905_10398_1_1993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_41 (ec99905_10398_1_592 e) ec99905_10398_1_265 (ec99905_10398_1_1978 e)

private theorem ec99905_10398_1_1994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) ec99905_10398_1_147 ec99905_10398_1_688 → @Eq Real ec99905_10398_1_396 ec99905_10398_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_708 ec99905_10398_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e ec99905_10398_1_396 ec99905_10398_1_147 ec99905_10398_1_708 ec99905_10398_1_688 (ec99905_10398_1_1980 e)

private theorem ec99905_10398_1_1995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_965 ec99905_10398_1_765) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1983 e (ec99905_10398_1_1585 e)

private theorem ec99905_10398_1_1996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_90 ec99905_10398_1_45) (Nat.add ec99905_10398_1_889 ec99905_10398_1_888) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1792 e (ec99905_10398_1_1742 e)

private theorem ec99905_10398_1_1997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 614399)) ec99905_10398_1_1137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1137 Bool.false (nat_lit 614399) (ec99905_10398_1_1988 e)

private theorem ec99905_10398_1_1998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1150 ec99905_10398_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1150 ec99905_10398_1_1342 Bool.false Bool.false (ec99905_10398_1_1989 e)

private theorem ec99905_10398_1_2000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657392904297472)) (ec99905_10398_1_1991 e)

private theorem ec99905_10398_1_2001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657392904297472)) (ec99905_10398_1_1991 e)

private theorem ec99905_10398_1_2002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_662 e) (ec99905_10398_1_1068 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_970 ec99905_10398_1_757) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1572 e (ec99905_10398_1_662 e) (ec99905_10398_1_1068 e) ec99905_10398_1_970 ec99905_10398_1_757 (ec99905_10398_1_1573 e (ec99905_10398_1_643 e) ec99905_10398_1_956 (nat_lit 64) (ec99905_10398_1_1566 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e))) (ec99905_10398_1_1935 e)

private theorem ec99905_10398_1_2003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1136 Bool.false (nat_lit 12799) (ec99905_10398_1_1995 e)

private theorem ec99905_10398_1_2004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_164 e) ec99905_10398_1_749 → @Eq Real (ec99905_10398_1_592 e) (ec99905_10398_1_164 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_682 ec99905_10398_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_592 e) (ec99905_10398_1_164 e) ec99905_10398_1_682 ec99905_10398_1_749 (ec99905_10398_1_1993 e)

private theorem ec99905_10398_1_2005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) ec99905_10398_1_396 ec99905_10398_1_710 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_592 e) ec99905_10398_1_396) (Nat.add ec99905_10398_1_686 ec99905_10398_1_710) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_592 e) ec99905_10398_1_396 ec99905_10398_1_686 ec99905_10398_1_710 (ec99905_10398_1_1992 e)

private theorem ec99905_10398_1_2006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1145 ec99905_10398_1_1222) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1145 ec99905_10398_1_1222 Bool.false Bool.false (ec99905_10398_1_1997 e)

private theorem ec99905_10398_1_2007 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_10398_1_86)) (Nat.mul (nat_lit 18446744073709551616) ec99905_10398_1_670) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1573 e ec99905_10398_1_86 ec99905_10398_1_670 (nat_lit 18446744073709551616) (ec99905_10398_1_2001 e)

private theorem ec99905_10398_1_2008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_10398_1_86) (Nat.mul (nat_lit 5) ec99905_10398_1_668) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e ec99905_10398_1_86 ec99905_10398_1_668 (nat_lit 5) (ec99905_10398_1_2000 e)

private theorem ec99905_10398_1_2010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1386 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1144 ec99905_10398_1_1386) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1144 ec99905_10398_1_1386 Bool.false Bool.false (ec99905_10398_1_2003 e)

private theorem ec99905_10398_1_2011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_433 ec99905_10398_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_878 ec99905_10398_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1758 e (ec99905_10398_1_1811 e)

private theorem ec99905_10398_1_2012 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_878 ec99905_10398_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2011 e ec99905_10398_1_417

private theorem ec99905_10398_1_2013 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_983 e) (ec99905_10398_1_756 e)) (Nat.add ec99905_10398_1_861 ec99905_10398_1_883) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1813 e (ec99905_10398_1_1763 e)

private theorem ec99905_10398_1_2014 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add (nat_lit 0) ec99905_10398_1_668) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1572 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_668 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_10398_1_1567 e)) (ec99905_10398_1_2000 e)

private theorem ec99905_10398_1_2015 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add (nat_lit 0) ec99905_10398_1_668) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2014 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_10398_1_2017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_90 ec99905_10398_1_45) (Nat.add ec99905_10398_1_864 ec99905_10398_1_865) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1817 e (ec99905_10398_1_1768 e)

private theorem ec99905_10398_1_2018 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_643 e) ec99905_10398_1_959 → @LT.lt Real Real.instLT ec99905_10398_1_160 (ec99905_10398_1_643 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_683 ec99905_10398_1_959) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1572 e ec99905_10398_1_160 (ec99905_10398_1_643 e) ec99905_10398_1_683 ec99905_10398_1_959 (ec99905_10398_1_2007 e)

private theorem ec99905_10398_1_2019 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 601599)) ec99905_10398_1_1124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1124 Bool.false (nat_lit 601599) (ec99905_10398_1_2012 e)

private theorem ec99905_10398_1_2020 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 23611832414348226068159)) ec99905_10398_1_690) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_690 Bool.true (nat_lit 23611832414348226068159) (ec99905_10398_1_2015 e)

private theorem ec99905_10398_1_2021 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1132 ec99905_10398_1_1220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1132 ec99905_10398_1_1220 Bool.false Bool.false (ec99905_10398_1_2019 e)

private theorem ec99905_10398_1_2022 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 94447329657392904297472) ec99905_10398_1_654 (Nat.add (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 64) ec99905_10398_1_947) ec99905_10398_1_757)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) s → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1975 e (ec99905_10398_1_1629 e)

private theorem ec99905_10398_1_2023 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 94447329657392904297472) ec99905_10398_1_654 (Nat.add (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (Nat.mul (Nat.succ (nat_lit 6)) (Nat.add (Nat.mul (nat_lit 64) ec99905_10398_1_947) ec99905_10398_1_757)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) s → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2022 e (nat_lit 6)

private theorem ec99905_10398_1_2024 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) s → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2023 e ((by decide +kernel))

private theorem ec99905_10398_1_2025 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) Bool.true → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2024 e Bool.true

private theorem ec99905_10398_1_2026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_712 ec99905_10398_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_712 ec99905_10398_1_1100 Bool.true Bool.false (ec99905_10398_1_2020 e)

private theorem ec99905_10398_1_2028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_604 e) (ec99905_10398_1_228 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_928 ec99905_10398_1_803) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1694 e (ec99905_10398_1_1932 e)

private theorem ec99905_10398_1_2029 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_928 ec99905_10398_1_803) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2028 e (ec99905_10398_1_221 e ec99905_10398_1_396 ec99905_10398_1_147 (ec99905_10398_1_604 e) (ec99905_10398_1_228 e) (ec99905_10398_1_621 e) (ec99905_10398_1_175 e (nat_lit 5) ec99905_10398_1_86 (ec99905_10398_1_143 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_422 e) (ec99905_10398_1_143 e) (ec99905_10398_1_422 e) (ec99905_10398_1_199 e ec99905_10398_1_86 (ec99905_10398_1_422 e) ec99905_10398_1_86 (ec99905_10398_1_422 e) (ec99905_10398_1_187 e) ec99905_10398_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_10398_1_422 e))) (ec99905_10398_1_187 e))) ec99905_10398_1_566)

private theorem ec99905_10398_1_2030 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_10398_1_160 (ec99905_10398_1_643 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_683 ec99905_10398_1_959) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2018 e (ec99905_10398_1_1614 e)

private theorem ec99905_10398_1_2031 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1127) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1127 Bool.false (nat_lit 63) (ec99905_10398_1_2029 e)

private theorem ec99905_10398_1_2032 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1121 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1139 ec99905_10398_1_1121) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1139 ec99905_10398_1_1121 Bool.false Bool.true (ec99905_10398_1_2031 e)

private theorem ec99905_10398_1_2033 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e)) (Nat.add ec99905_10398_1_796 ec99905_10398_1_813) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1848 e (ec99905_10398_1_1823 e)

private theorem ec99905_10398_1_2035 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_392 ec99905_10398_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_709 ec99905_10398_1_902) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1960 e (ec99905_10398_1_1722 e)

private theorem ec99905_10398_1_2036 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_709 ec99905_10398_1_902) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2035 e ec99905_10398_1_565

private theorem ec99905_10398_1_2037 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1067 e) (ec99905_10398_1_1025 e)) (Nat.add ec99905_10398_1_831 ec99905_10398_1_844) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1860 e (ec99905_10398_1_1820 e)

private theorem ec99905_10398_1_2038 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_47 ec99905_10398_1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_856 ec99905_10398_1_702) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1778 e (ec99905_10398_1_1906 e)

private theorem ec99905_10398_1_2039 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_856 ec99905_10398_1_702) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2038 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_10398_1_2040 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 614399)) ec99905_10398_1_1092) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1092 Bool.false (nat_lit 614399) (ec99905_10398_1_2036 e)

private theorem ec99905_10398_1_2042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_10398_1_82 ec99905_10398_1_451 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_905 ec99905_10398_1_719) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1774 e (ec99905_10398_1_1929 e)

private theorem ec99905_10398_1_2043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_905 ec99905_10398_1_719) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2042 e ec99905_10398_1_304

private theorem ec99905_10398_1_2046 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1073) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1073 Bool.false (nat_lit 12799) (ec99905_10398_1_2039 e)

private theorem ec99905_10398_1_2047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1239 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1101 ec99905_10398_1_1239) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1101 ec99905_10398_1_1239 Bool.false Bool.false (ec99905_10398_1_2040 e)

private theorem ec99905_10398_1_2048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_392 ec99905_10398_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_705 ec99905_10398_1_881) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1966 e (ec99905_10398_1_1746 e)

private theorem ec99905_10398_1_2049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_705 ec99905_10398_1_881) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2048 e ec99905_10398_1_565

private theorem ec99905_10398_1_2050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 49)) ec99905_10398_1_1098) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1098 Bool.false (nat_lit 49) (ec99905_10398_1_2043 e)

private theorem ec99905_10398_1_2051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1025 e) (ec99905_10398_1_1051 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_847 ec99905_10398_1_1170) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1839 e (ec99905_10398_1_1871 e)

private theorem ec99905_10398_1_2052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e)) (Nat.add ec99905_10398_1_782 ec99905_10398_1_795) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1873 e (ec99905_10398_1_1842 e)

private theorem ec99905_10398_1_2053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_47 ec99905_10398_1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_842 ec99905_10398_1_699) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1808 e (ec99905_10398_1_1918 e)

private theorem ec99905_10398_1_2054 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_842 ec99905_10398_1_699) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2053 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_10398_1_2055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1171 ec99905_10398_1_1225) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1973 e (ec99905_10398_1_1749 e)

private theorem ec99905_10398_1_2056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 601599)) ec99905_10398_1_1077) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1077 Bool.false (nat_lit 601599) (ec99905_10398_1_2049 e)

private theorem ec99905_10398_1_2057 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1418 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1105 ec99905_10398_1_1418) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1105 ec99905_10398_1_1418 Bool.false Bool.false (ec99905_10398_1_2050 e)

private theorem ec99905_10398_1_2058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_10398_1_82 ec99905_10398_1_451 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_877 ec99905_10398_1_727) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1800 e (ec99905_10398_1_1943 e)

private theorem ec99905_10398_1_2059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_877 ec99905_10398_1_727) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2058 e ec99905_10398_1_304

private theorem ec99905_10398_1_2060 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1065) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1065 Bool.false (nat_lit 12799) (ec99905_10398_1_2054 e)

private theorem ec99905_10398_1_2061 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_847 ec99905_10398_1_1170) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2051 e (ec99905_10398_1_221 e (ec99905_10398_1_952 e) (ec99905_10398_1_919 e) (ec99905_10398_1_1025 e) (ec99905_10398_1_1051 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_362 e (ec99905_10398_1_952 e)) (ec99905_10398_1_1025 e) (ec99905_10398_1_1061 e) (ec99905_10398_1_199 e (ec99905_10398_1_952 e) (ec99905_10398_1_422 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1061 e) (ec99905_10398_1_187 e) (ec99905_10398_1_954 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_10398_1_143 e) ec99905_10398_1_86 (ec99905_10398_1_1013 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1022 e))) (ec99905_10398_1_955 e (ec99905_10398_1_143 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_422 e) (ec99905_10398_1_1061 e) (ec99905_10398_1_954 e) (ec99905_10398_1_187 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_10398_1_143 e) (ec99905_10398_1_1013 e) ec99905_10398_1_86 (ec99905_10398_1_1013 e) (ec99905_10398_1_1017 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_10398_1_143 e) (ec99905_10398_1_748 e) ec99905_10398_1_396 (ec99905_10398_1_868 e) (ec99905_10398_1_604 e) (ec99905_10398_1_884 e) (ec99905_10398_1_621 e)) (ec99905_10398_1_914 e))

private theorem ec99905_10398_1_2062 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_655 e) (ec99905_10398_1_628 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_764 ec99905_10398_1_1173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1885 e (ec99905_10398_1_1853 e)

private theorem ec99905_10398_1_2063 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_764 ec99905_10398_1_1173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2062 e (ec99905_10398_1_1314 e ec_h0)

private theorem ec99905_10398_1_2064 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1238 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1097 ec99905_10398_1_1238) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1097 ec99905_10398_1_1238 Bool.false Bool.false (ec99905_10398_1_2056 e)

private theorem ec99905_10398_1_2065 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 49)) ec99905_10398_1_1086) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1086 Bool.false (nat_lit 49) (ec99905_10398_1_2059 e)

private theorem ec99905_10398_1_2066 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_756 e) (ec99905_10398_1_525 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_891 ec99905_10398_1_759) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1786 e (ec99905_10398_1_1968 e)

private theorem ec99905_10398_1_2067 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_891 ec99905_10398_1_759) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2066 e (ec99905_10398_1_507 e ec99905_10398_1_396 ec99905_10398_1_147 (ec99905_10398_1_756 e) (ec99905_10398_1_525 e) (ec99905_10398_1_777 e) (ec99905_10398_1_510 e (nat_lit 5) ec99905_10398_1_86 (ec99905_10398_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_645 e) (ec99905_10398_1_481 e) (ec99905_10398_1_645 e) (ec99905_10398_1_511 e ec99905_10398_1_86 (ec99905_10398_1_645 e) ec99905_10398_1_86 (ec99905_10398_1_645 e) (ec99905_10398_1_509 e) ec99905_10398_1_103 (ec99905_10398_1_648 e)) (ec99905_10398_1_509 e))) ec99905_10398_1_566)

private theorem ec99905_10398_1_2068 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1306) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1306 Bool.false (nat_lit 12799) (ec99905_10398_1_2063 e ec_h0)

private theorem ec99905_10398_1_2069 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1312) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1312 Bool.false (nat_lit 63) (ec99905_10398_1_2061 e)

private theorem ec99905_10398_1_2070 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1099 ec99905_10398_1_1411) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1099 ec99905_10398_1_1411 Bool.false Bool.false (ec99905_10398_1_2065 e)

private theorem ec99905_10398_1_2071 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1268 e) (ec99905_10398_1_1259 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_810 ec99905_10398_1_1167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1893 e (ec99905_10398_1_1870 e)

private theorem ec99905_10398_1_2072 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_810 ec99905_10398_1_1167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2071 e (ec99905_10398_1_1260 e)

private theorem ec99905_10398_1_2073 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1102) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1102 Bool.false (nat_lit 63) (ec99905_10398_1_2067 e)

private theorem ec99905_10398_1_2075 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1293 e) (ec99905_10398_1_1268 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_800 ec99905_10398_1_811) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1915 e (ec99905_10398_1_1866 e)

private theorem ec99905_10398_1_2078 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_800 ec99905_10398_1_811) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2075 e (ec99905_10398_1_1281 e)

private theorem ec99905_10398_1_2079 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1309) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1309 Bool.false (nat_lit 63) (ec99905_10398_1_2072 e)

private theorem ec99905_10398_1_2080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_744 ec99905_10398_1_1166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1905 e (ec99905_10398_1_1882 e)

private theorem ec99905_10398_1_2081 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_744 ec99905_10398_1_1166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2080 e ((ec99905_10398_1_754 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_10398_1_754 e).1 ((ec99905_10398_1_390 e).1 (ec99905_10398_1_908 e ec_h0)) (ec99905_10398_1_915 e ec_h0)))

private theorem ec99905_10398_1_2082 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_434 e) (ec99905_10398_1_488 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_724 ec99905_10398_1_747) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1913 e (ec99905_10398_1_1880 e)

private theorem ec99905_10398_1_2083 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_724 ec99905_10398_1_747) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2082 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10398_1_412 e) (ec99905_10398_1_452 e) (ec99905_10398_1_285 e))

private theorem ec99905_10398_1_2084 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1089) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1089 Bool.false (nat_lit 63) (ec99905_10398_1_2078 e)

private theorem ec99905_10398_1_2085 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_655 e) ec99905_10398_1_460) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1883 e (ec99905_10398_1_1930 e)

private theorem ec99905_10398_1_2086 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1237 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1310 ec99905_10398_1_1237) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1310 ec99905_10398_1_1237 Bool.false Bool.false (ec99905_10398_1_2079 e)

private theorem ec99905_10398_1_2087 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1041) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1041 Bool.false (nat_lit 12799) (ec99905_10398_1_2083 e)

private theorem ec99905_10398_1_2088 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1296) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1296 Bool.false (nat_lit 12799) (ec99905_10398_1_2081 e ec_h0)

private theorem ec99905_10398_1_2089 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1145 ec99905_10398_1_1222) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2006 e (ec99905_10398_1_1785 e)

private theorem ec99905_10398_1_2090 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1054 ec99905_10398_1_1226) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1054 ec99905_10398_1_1226 Bool.false Bool.false (ec99905_10398_1_2087 e)

private theorem ec99905_10398_1_2091 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_46 ec99905_10398_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_821 ec99905_10398_1_1140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1818 e (ec99905_10398_1_1996 e)

private theorem ec99905_10398_1_2092 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_821 ec99905_10398_1_1140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2091 e ec99905_10398_1_296

private theorem ec99905_10398_1_2093 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_683 ec99905_10398_1_959) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2030 e (ec99905_10398_1_1717 e ec_h0)

private theorem ec99905_10398_1_2094 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1180 ec99905_10398_1_738) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1865 e ec_h0 (ec99905_10398_1_1967 e)

private theorem ec99905_10398_1_2095 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) (Nat.add ec99905_10398_1_733 ec99905_10398_1_725) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1912 e (ec99905_10398_1_1927 e)

private theorem ec99905_10398_1_2096 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) (Nat.add ec99905_10398_1_743 ec99905_10398_1_723) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1904 e (ec99905_10398_1_1941 e)

private theorem ec99905_10398_1_2097 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1295) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1295 Bool.false (nat_lit 12799) (ec99905_10398_1_2092 e)

private theorem ec99905_10398_1_2098 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (ec99905_10398_1_1293 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_767 ec99905_10398_1_792) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1959 e (ec99905_10398_1_1887 e)

private theorem ec99905_10398_1_2099 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 1279)) ec99905_10398_1_1116) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1116 Bool.true (nat_lit 1279) (ec99905_10398_1_2093 e ec_h0)

private theorem ec99905_10398_1_2100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1076 e)) (ec99905_10398_1_680 ec99905_10398_1_343) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 264670000) ec99905_10398_1_669 (Nat.add (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (Nat.mul (Nat.succ n) (Nat.add (ec99905_10398_1_680 ec99905_10398_1_343) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717) (ec99905_10398_1_680 ec99905_10398_1_343) (ec99905_10398_1_2085 e)

private theorem ec99905_10398_1_2101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1425 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1305 ec99905_10398_1_1425) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1305 ec99905_10398_1_1425 Bool.true Bool.true (ec99905_10398_1_2094 e ec_h0)

private theorem ec99905_10398_1_2102 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) (Nat.add ec99905_10398_1_714 ec99905_10398_1_715) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1921 e (ec99905_10398_1_1944 e)

private theorem ec99905_10398_1_2103 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1083 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1303 ec99905_10398_1_1083) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1303 ec99905_10398_1_1083 Bool.false Bool.false (ec99905_10398_1_2097 e)

private theorem ec99905_10398_1_2104 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1101 ec99905_10398_1_1239) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2047 e (ec99905_10398_1_1681 e)

private theorem ec99905_10398_1_2105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1132 ec99905_10398_1_1220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2021 e (ec99905_10398_1_1790 e)

private theorem ec99905_10398_1_2106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1174 ec99905_10398_1_742) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1895 e ec_h0 (ec99905_10398_1_1974 e)

private theorem ec99905_10398_1_2107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_10398_1_439 ec99905_10398_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_718 ec99905_10398_1_707) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1949 e (ec99905_10398_1_1945 e)

private theorem ec99905_10398_1_2108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_718 ec99905_10398_1_707) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2107 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_10398_1_2109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1365 ec99905_10398_1_1437) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1365 ec99905_10398_1_1437 Bool.false Bool.false (ec99905_10398_1_2104 e)

private theorem ec99905_10398_1_2110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1424 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1300 ec99905_10398_1_1424) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1300 ec99905_10398_1_1424 Bool.true Bool.true (ec99905_10398_1_2106 e ec_h0)

private theorem ec99905_10398_1_2112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 1226)) ec99905_10398_1_1030) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1030 Bool.true (nat_lit 1226) (ec99905_10398_1_2108 e)

private theorem ec99905_10398_1_2114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1097 ec99905_10398_1_1238) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2064 e (ec99905_10398_1_1683 e)

private theorem ec99905_10398_1_2115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_46 ec99905_10398_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_818 ec99905_10398_1_1129) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1838 e (ec99905_10398_1_2017 e)

private theorem ec99905_10398_1_2116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_10398_1_439 ec99905_10398_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_730 ec99905_10398_1_701) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1956 e (ec99905_10398_1_1952 e)

private theorem ec99905_10398_1_2117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_730 ec99905_10398_1_701) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2116 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_10398_1_2118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_818 ec99905_10398_1_1129) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2115 e ec99905_10398_1_296

private theorem ec99905_10398_1_2120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1370 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1037 ec99905_10398_1_1370) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1037 ec99905_10398_1_1370 Bool.true Bool.false (ec99905_10398_1_2112 e)

private theorem ec99905_10398_1_2121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 1226)) ec99905_10398_1_1028) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1028 Bool.true (nat_lit 1226) (ec99905_10398_1_2117 e)

private theorem ec99905_10398_1_2122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1266) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1266 Bool.false (nat_lit 12799) (ec99905_10398_1_2118 e)

private theorem ec99905_10398_1_2123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1118 e) (ec99905_10398_1_1308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_900 ec99905_10398_1_1117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1752 e (ec99905_10398_1_2037 e)

private theorem ec99905_10398_1_2124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1067 e) (ec99905_10398_1_1146 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_822 ec99905_10398_1_1135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1861 e (ec99905_10398_1_2013 e)

private theorem ec99905_10398_1_2125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1443 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1352 ec99905_10398_1_1443) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1352 ec99905_10398_1_1443 Bool.false Bool.false (ec99905_10398_1_2114 e)

private theorem ec99905_10398_1_2127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1367 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1039 ec99905_10398_1_1367) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1039 ec99905_10398_1_1367 Bool.true Bool.false (ec99905_10398_1_2121 e)

private theorem ec99905_10398_1_2128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1074 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1279 ec99905_10398_1_1074) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1279 ec99905_10398_1_1074 Bool.false Bool.false (ec99905_10398_1_2122 e)

private theorem ec99905_10398_1_2129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_822 ec99905_10398_1_1135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2124 e (ec99905_10398_1_507 e (ec99905_10398_1_952 e) (ec99905_10398_1_919 e) (ec99905_10398_1_1067 e) (ec99905_10398_1_1146 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_589 e (ec99905_10398_1_952 e)) (ec99905_10398_1_1067 e) (ec99905_10398_1_1113 e) (ec99905_10398_1_511 e (ec99905_10398_1_952 e) (ec99905_10398_1_645 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1113 e) (ec99905_10398_1_509 e) (ec99905_10398_1_954 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_10398_1_952 e) (ec99905_10398_1_645 e) ec99905_10398_1_86 (ec99905_10398_1_645 e) (ec99905_10398_1_648 e))) (ec99905_10398_1_955 e (ec99905_10398_1_481 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_645 e) (ec99905_10398_1_1113 e) (ec99905_10398_1_954 e) (ec99905_10398_1_509 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_10398_1_952 e) ec99905_10398_1_86 (ec99905_10398_1_645 e) (ec99905_10398_1_645 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_10398_1_645 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_10398_1_481 e) (ec99905_10398_1_748 e) ec99905_10398_1_396 (ec99905_10398_1_983 e) (ec99905_10398_1_756 e) (ec99905_10398_1_986 e) (ec99905_10398_1_777 e)) (ec99905_10398_1_914 e))

private theorem ec99905_10398_1_2132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_900 ec99905_10398_1_1117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2123 e (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_10398_1_952 e) (ec99905_10398_1_659 e) (ec99905_10398_1_605 e) (ec99905_10398_1_1118 e) (ec99905_10398_1_1308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_984 e (ec99905_10398_1_659 e)) (ec99905_10398_1_1118 e) (ec99905_10398_1_1154 e) (ec99905_10398_1_955 e (ec99905_10398_1_659 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_781 e) (ec99905_10398_1_1154 e) (ec99905_10398_1_954 e) (ec99905_10398_1_666 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_10398_1_659 e) (ec99905_10398_1_1013 e) ec99905_10398_1_86 (ec99905_10398_1_1013 e) (ec99905_10398_1_1017 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_659 e) (ec99905_10398_1_952 e) (ec99905_10398_1_781 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1154 e) (ec99905_10398_1_666 e) (ec99905_10398_1_954 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_10398_1_659 e) ec99905_10398_1_86 (ec99905_10398_1_1013 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1022 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_10398_1_952 e) (ec99905_10398_1_481 e) (ec99905_10398_1_143 e) (ec99905_10398_1_1067 e) (ec99905_10398_1_1025 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_1067 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_1025 e))) (ec99905_10398_1_608 e))

private theorem ec99905_10398_1_2134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1284) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1284 Bool.false (nat_lit 63) (ec99905_10398_1_2129 e)

private theorem ec99905_10398_1_2135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1282) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1282 Bool.false (nat_lit 63) (ec99905_10398_1_2132 e)

private theorem ec99905_10398_1_2137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1299 ec99905_10398_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1299 ec99905_10398_1_1313 Bool.false Bool.false (ec99905_10398_1_2134 e)

private theorem ec99905_10398_1_2138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1438 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1298 ec99905_10398_1_1438) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1298 ec99905_10398_1_1438 Bool.false Bool.false (ec99905_10398_1_2135 e)

private theorem ec99905_10398_1_2140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_592 e) (ec99905_10398_1_164 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_682 ec99905_10398_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2004 e (ec99905_10398_1_1977 e)

private theorem ec99905_10398_1_2141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_592 e) ec99905_10398_1_396) (Nat.add ec99905_10398_1_686 ec99905_10398_1_710) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2005 e (ec99905_10398_1_1979 e)

private theorem ec99905_10398_1_2142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_682 ec99905_10398_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2140 e (ec99905_10398_1_941 e)

private theorem ec99905_10398_1_2144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_784 ec99905_10398_1_1090) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1869 e (ec99905_10398_1_2033 e)

private theorem ec99905_10398_1_2145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1211 ec99905_10398_1_1307) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1793 e ec_h0 (ec99905_10398_1_2068 e ec_h0)

private theorem ec99905_10398_1_2146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1031) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1031 Bool.false (nat_lit 63) (ec99905_10398_1_2142 e)

private theorem ec99905_10398_1_2148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_396 ec99905_10398_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_708 ec99905_10398_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1994 e (ec99905_10398_1_2008 e)

private theorem ec99905_10398_1_2149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_708 ec99905_10398_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2148 e ec99905_10398_1_566

private theorem ec99905_10398_1_2150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1027 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1040 ec99905_10398_1_1027) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1040 ec99905_10398_1_1027 Bool.false Bool.false (ec99905_10398_1_2146 e)

private theorem ec99905_10398_1_2151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1054 ec99905_10398_1_1226) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2090 e (ec99905_10398_1_1745 e)

private theorem ec99905_10398_1_2152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1014) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1014 Bool.false (nat_lit 63) (ec99905_10398_1_2149 e)

private theorem ec99905_10398_1_2153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_784 ec99905_10398_1_1090) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2144 e (ec99905_10398_1_1613 e)

private theorem ec99905_10398_1_2154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1240) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1240 Bool.false (nat_lit 12799) (ec99905_10398_1_2153 e)

private theorem ec99905_10398_1_2155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1213 ec99905_10398_1_1304) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1799 e ec_h0 (ec99905_10398_1_2088 e ec_h0)

private theorem ec99905_10398_1_2156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_762 ec99905_10398_1_1071) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1896 e (ec99905_10398_1_2052 e)

private theorem ec99905_10398_1_2157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1252 ec99905_10398_1_1212) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1252 ec99905_10398_1_1212 Bool.false Bool.false (ec99905_10398_1_2154 e)

private theorem ec99905_10398_1_2158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_762 ec99905_10398_1_1071) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2156 e (ec99905_10398_1_1613 e)

private theorem ec99905_10398_1_2159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_819 e) (ec99905_10398_1_772 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_935 ec99905_10398_1_1019) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1667 e (ec99905_10398_1_2141 e)

private theorem ec99905_10398_1_2160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_935 ec99905_10398_1_1019) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2159 e (ec99905_10398_1_776 e)

private theorem ec99905_10398_1_2161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 264670000) ec99905_10398_1_669 (Nat.add (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (Nat.mul (Nat.succ n) (Nat.add (ec99905_10398_1_680 ec99905_10398_1_343) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2100 e (ec99905_10398_1_1824 e)

private theorem ec99905_10398_1_2162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 264670000) ec99905_10398_1_669 (Nat.add (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (Nat.mul (Nat.succ (nat_lit 12799)) (Nat.add (ec99905_10398_1_680 ec99905_10398_1_343) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2161 e (nat_lit 12799)

private theorem ec99905_10398_1_2163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2162 e ((by decide +kernel))

private theorem ec99905_10398_1_2164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1228 Bool.false (nat_lit 12799) (ec99905_10398_1_2158 e)

private theorem ec99905_10398_1_2165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_802 ec99905_10398_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1847 e (ec99905_10398_1_2095 e)

private theorem ec99905_10398_1_2166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1233) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1233 Bool.false (nat_lit 63) (ec99905_10398_1_2160 e)

private theorem ec99905_10398_1_2167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_798 ec99905_10398_1_1042) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1857 e (ec99905_10398_1_2096 e)

private theorem ec99905_10398_1_2168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_779 ec99905_10398_1_1036) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1872 e (ec99905_10398_1_2102 e)

private theorem ec99905_10398_1_2169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1175 ec99905_10398_1_1115) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1962 e (ec99905_10398_1_2073 e)

private theorem ec99905_10398_1_2171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1440 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1345 ec99905_10398_1_1440) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1345 ec99905_10398_1_1440 Bool.false Bool.true (ec99905_10398_1_2169 e)

private theorem ec99905_10398_1_2172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1144 ec99905_10398_1_1386) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2010 e (ec99905_10398_1_2055 e)

private theorem ec99905_10398_1_2174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_767 ec99905_10398_1_792) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) ↦ ec99905_10398_1_2098 e (ec99905_10398_1_1940 e ec_h0 h)

private theorem ec99905_10398_1_2175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1064) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1064 Bool.false (nat_lit 63) (ec99905_10398_1_2174 e ec_h0 h)

private theorem ec99905_10398_1_2176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1151 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1075 ec99905_10398_1_1151) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1075 ec99905_10398_1_1151 Bool.false Bool.true (ec99905_10398_1_2175 e ec_h0 h)

private theorem ec99905_10398_1_2179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_802 ec99905_10398_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2165 e (ec99905_10398_1_1685 e ec_h0)

private theorem ec99905_10398_1_2180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1199) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1199 Bool.false (nat_lit 12799) (ec99905_10398_1_2179 e ec_h0)

private theorem ec99905_10398_1_2182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1210 ec99905_10398_1_1395) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1210 ec99905_10398_1_1395 Bool.false Bool.false (ec99905_10398_1_2180 e ec_h0)

private theorem ec99905_10398_1_2183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_712 ec99905_10398_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2026 e (ec99905_10398_1_2084 e)

private theorem ec99905_10398_1_2184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1252 ec99905_10398_1_1212) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2157 e (ec99905_10398_1_1812 e ec_h0)

private theorem ec99905_10398_1_2185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1421 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1230 ec99905_10398_1_1421) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1230 ec99905_10398_1_1421 Bool.true Bool.false (ec99905_10398_1_2183 e)

private theorem ec99905_10398_1_2186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1139 ec99905_10398_1_1121) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2032 e (ec99905_10398_1_2099 e ec_h0)

private theorem ec99905_10398_1_2187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1303 ec99905_10398_1_1083) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2103 e (ec99905_10398_1_2046 e)

private theorem ec99905_10398_1_2188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1387 ec99905_10398_1_1447) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1387 ec99905_10398_1_1447 Bool.false Bool.false (ec99905_10398_1_2187 e)

private theorem ec99905_10398_1_2189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1150 ec99905_10398_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1998 e (ec99905_10398_1_2151 e)

private theorem ec99905_10398_1_2190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_779 ec99905_10398_1_1036) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2168 e (ec99905_10398_1_1878 e ec_h0)

private theorem ec99905_10398_1_2191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1193) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1193 Bool.true (nat_lit 12799) (ec99905_10398_1_2190 e ec_h0)

private theorem ec99905_10398_1_2192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1217 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1205 ec99905_10398_1_1217) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1205 ec99905_10398_1_1217 Bool.true Bool.false (ec99905_10398_1_2191 e ec_h0)

private theorem ec99905_10398_1_2193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1279 ec99905_10398_1_1074) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2128 e (ec99905_10398_1_2060 e)

private theorem ec99905_10398_1_2194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1372 ec99905_10398_1_1445) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1372 ec99905_10398_1_1445 Bool.false Bool.false (ec99905_10398_1_2193 e)

private theorem ec99905_10398_1_2195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1037 ec99905_10398_1_1370) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2120 e (ec99905_10398_1_2089 e)

private theorem ec99905_10398_1_2196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1299 ec99905_10398_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2137 e (ec99905_10398_1_2069 e)

private theorem ec99905_10398_1_2197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1105 ec99905_10398_1_1418) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2057 e (ec99905_10398_1_2145 e ec_h0)

private theorem ec99905_10398_1_2198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1039 ec99905_10398_1_1367) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2127 e (ec99905_10398_1_2105 e)

private theorem ec99905_10398_1_2199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1204 ec99905_10398_1_1339) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1840 e (ec99905_10398_1_2186 e ec_h0)

private theorem ec99905_10398_1_2200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1099 ec99905_10398_1_1411) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2070 e (ec99905_10398_1_2155 e ec_h0)

private theorem ec99905_10398_1_2201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1310 ec99905_10398_1_1237) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2086 e (ec99905_10398_1_2166 e)

private theorem ec99905_10398_1_2202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1040 ec99905_10398_1_1027) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2150 e (ec99905_10398_1_2152 e)

private theorem ec99905_10398_1_2203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1468 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1286 ec99905_10398_1_1468) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1286 ec99905_10398_1_1468 Bool.false Bool.false (ec99905_10398_1_2202 e)

private theorem ec99905_10398_1_2204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1352 ec99905_10398_1_1443) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2125 e (ec99905_10398_1_2172 e)

private theorem ec99905_10398_1_2206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1365 ec99905_10398_1_1437) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2109 e (ec99905_10398_1_2189 e)

private theorem ec99905_10398_1_2207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1305 ec99905_10398_1_1425) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2101 e ec_h0 (ec99905_10398_1_2195 e)

private theorem ec99905_10398_1_2208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1477 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1466 ec99905_10398_1_1477) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1466 ec99905_10398_1_1477 Bool.true Bool.false (ec99905_10398_1_2207 e ec_h0)

private theorem ec99905_10398_1_2209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1300 ec99905_10398_1_1424) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2110 e ec_h0 (ec99905_10398_1_2198 e)

private theorem ec99905_10398_1_2210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1463 ec99905_10398_1_1481) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1463 ec99905_10398_1_1481 Bool.true Bool.false (ec99905_10398_1_2209 e ec_h0)

private theorem ec99905_10398_1_2211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1298 ec99905_10398_1_1438) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2138 e (ec99905_10398_1_2196 e)

private theorem ec99905_10398_1_2212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1210 ec99905_10398_1_1395) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2182 e ec_h0 (ec99905_10398_1_2184 e ec_h0)

private theorem ec99905_10398_1_2213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1345 ec99905_10398_1_1440) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2171 e (ec99905_10398_1_2199 e ec_h0)

private theorem ec99905_10398_1_2214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1472 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1475 ec99905_10398_1_1472) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1475 ec99905_10398_1_1472 Bool.true Bool.true (ec99905_10398_1_2213 e ec_h0)

private theorem ec99905_10398_1_2215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1387 ec99905_10398_1_1447) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2188 e (ec99905_10398_1_2197 e ec_h0)

private theorem ec99905_10398_1_2216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1489 ec99905_10398_1_1493) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1489 ec99905_10398_1_1493 Bool.false Bool.true (ec99905_10398_1_2215 e ec_h0)

private theorem ec99905_10398_1_2217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1230 ec99905_10398_1_1421) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2185 e (ec99905_10398_1_2201 e)

private theorem ec99905_10398_1_2218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1490 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1458 ec99905_10398_1_1490) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1458 ec99905_10398_1_1490 Bool.true Bool.false (ec99905_10398_1_2217 e)

private theorem ec99905_10398_1_2219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1372 ec99905_10398_1_1445) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2194 e (ec99905_10398_1_2200 e ec_h0)

private theorem ec99905_10398_1_2220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1499 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1487 ec99905_10398_1_1499) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1487 ec99905_10398_1_1499 Bool.false Bool.true (ec99905_10398_1_2219 e ec_h0)

private theorem ec99905_10398_1_2222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1463 ec99905_10398_1_1481) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2210 e ec_h0 (ec99905_10398_1_2204 e)

private theorem ec99905_10398_1_2223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1286 ec99905_10398_1_1468) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2203 e (ec99905_10398_1_2211 e)

private theorem ec99905_10398_1_2224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1577 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1516 ec99905_10398_1_1577) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1516 ec99905_10398_1_1577 Bool.true Bool.true (ec99905_10398_1_2222 e ec_h0)

private theorem ec99905_10398_1_2225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1466 ec99905_10398_1_1477) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2208 e ec_h0 (ec99905_10398_1_2206 e)

private theorem ec99905_10398_1_2226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1561 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1514 ec99905_10398_1_1561 Bool.true Bool.true (ec99905_10398_1_2225 e ec_h0)

private theorem ec99905_10398_1_2227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1458 ec99905_10398_1_1490) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2218 e (ec99905_10398_1_2223 e)

private theorem ec99905_10398_1_2228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1521 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1518 ec99905_10398_1_1521 Bool.true Bool.true (ec99905_10398_1_2227 e)

private theorem ec99905_10398_1_2229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_466 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_91 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_837 e ec_h0

private theorem ec99905_10398_1_2230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → @LT.lt Real Real.instLT (ec99905_10398_1_108 e) (ec99905_10398_1_1236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e) h

private theorem ec99905_10398_1_2231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_171 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1236 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_10398_1_171 e) (ec99905_10398_1_1236 e) (ec99905_10398_1_2230 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_512 e) (ec99905_10398_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_464 e) (ec99905_10398_1_512 e) (ec99905_10398_1_916 e ec_h0) (ec99905_10398_1_946 e)) (ec99905_10398_1_2229 e ec_h0))

private theorem ec99905_10398_1_2232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_171 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1236 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) ↦ ec99905_10398_1_2231 e ec_h0 h

private theorem ec99905_10398_1_2233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1068 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e)) ↦ ec99905_10398_1_1072 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec99905_10398_1_1070 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_10398_1_1185 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_10398_1_591 e) (ec99905_10398_1_1068 e)).2.2.2.2.2.1 (ec99905_10398_1_561 e).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1188 e) (ec99905_10398_1_1185 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e) (ec99905_10398_1_1188 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_10398_1_1236 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec99905_10398_1_1223 e).2 h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_171 e) (ec99905_10398_1_1236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_512 e) (ec99905_10398_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_464 e) (ec99905_10398_1_512 e) (ec99905_10398_1_122 e ec99905_10398_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1 (ec99905_10398_1_946 e)) (ec99905_10398_1_2229 e ec_h0)) (ec99905_10398_1_2230 e h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_10398_1_1192 e) (ec99905_10398_1_1188 e) (ec99905_10398_1_1442 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_10398_1_1188 e) (ec99905_10398_1_1185 e) (ec99905_10398_1_1162 e))))

private theorem ec99905_10398_1_2234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) (h_1 : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e) (fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) (Nat.add ec99905_10398_1_1516 ec99905_10398_1_1577) (ec99905_10398_1_2224 e ec_h0 (ec99905_10398_1_2220 e ec_h0 (ec99905_10398_1_1543 e ec99905_10398_1_1453 ec99905_10398_1_1444 Bool.true Bool.true (ec99905_10398_1_2136 e ec_h0 (ec99905_10398_1_1543 e ec99905_10398_1_1194 ec99905_10398_1_1234 Bool.true Bool.false (ec99905_10398_1_1550 e ec99905_10398_1_1181 Bool.true (nat_lit 3199) (ec99905_10398_1_1826 e (ec99905_10398_1_2232 e ec_h0 h_1))) (ec99905_10398_1_2164 e))) (ec99905_10398_1_1831 e ec_h0 (ec99905_10398_1_2192 e ec_h0 (ec99905_10398_1_1550 e ec99905_10398_1_1206 Bool.false (nat_lit 12799) (ec99905_10398_1_2167 e (ec99905_10398_1_1095 e (ec99905_10398_1_799 e) (ec99905_10398_1_2233 e ec_h0 h_1 h_2) (ec99905_10398_1_2025 e (ec99905_10398_1_2228 e (ec99905_10398_1_2214 e ec_h0 (ec99905_10398_1_1571 e ec99905_10398_1_1323 ec99905_10398_1_1439 Bool.true Bool.true (ec99905_10398_1_2176 e ec_h0 h (ec99905_10398_1_1570 e ec99905_10398_1_1141 Bool.true (nat_lit 56) (ec99905_10398_1_2002 e (ec99905_10398_1_1072 e (ec99905_10398_1_662 e) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec99905_10398_1_1070 e (ec99905_10398_1_662 e)) (ec99905_10398_1_1076 e) (ec99905_10398_1_872 e) (ec99905_10398_1_1095 e (ec99905_10398_1_643 e) (ec99905_10398_1_2233 e ec_h0 h_1 h_2)) (ec99905_10398_1_2163 e (ec99905_10398_1_2226 e ec_h0 (ec99905_10398_1_2216 e ec_h0 (ec99905_10398_1_1534 e ec99905_10398_1_1403 ec99905_10398_1_1449 Bool.true Bool.false (ec99905_10398_1_2126 e ec_h0 (ec99905_10398_1_1535 e ec99905_10398_1_1186 Bool.true (nat_lit 3199) (ec99905_10398_1_1816 e (ec99905_10398_1_2232 e ec_h0 h_1)))) (ec99905_10398_1_2212 e ec_h0)))))))))) (ec99905_10398_1_2221 e ec_h0))))))))))))) ((by decide +kernel))) fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) (Nat.add ec99905_10398_1_652 ec99905_10398_1_658) (ec99905_10398_1_1290 e ec99905_10398_1_652 ec99905_10398_1_658 Bool.true Bool.true (ec99905_10398_1_1290 e ec99905_10398_1_500 ec99905_10398_1_324 Bool.true Bool.false (ec99905_10398_1_1291 e (ec99905_10398_1_1192 e) ec99905_10398_1_191 ec99905_10398_1_319 ec99905_10398_1_287 (ec99905_10398_1_1289 e ec99905_10398_1_64 (ec99905_10398_1_1192 e) ec99905_10398_1_470 (ec99905_10398_1_1287 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1283 e) ec99905_10398_1_86 ec99905_10398_1_213 (nat_lit 1637351424) (ec99905_10398_1_1289 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6549405704)) (ec99905_10398_1_1488 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) (Nat.add ec99905_10398_1_541 ec99905_10398_1_647) (ec99905_10398_1_1192 e) ec99905_10398_1_191 (ec99905_10398_1_132 ec99905_10398_1_13) ec99905_10398_1_288 (ec99905_10398_1_1400 e ec99905_10398_1_13 (ec99905_10398_1_1192 e) ec99905_10398_1_290 (ec99905_10398_1_1500 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_10398_1_1397 e) ec99905_10398_1_158 ec99905_10398_1_288 (ec99905_10398_1_1410 e (nat_lit 1637351424) (ec99905_10398_1_1580 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1397 e) ec99905_10398_1_541 ec99905_10398_1_647 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_1397 e) ec99905_10398_1_497 Bool.true (nat_lit 65535) (ec99905_10398_1_1404 e ec99905_10398_1_144 (ec99905_10398_1_1200 e) ec99905_10398_1_253 ec99905_10398_1_305 (ec99905_10398_1_1405 e ec99905_10398_1_86 ec99905_10398_1_210 (nat_lit 25000) (ec99905_10398_1_1396 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553862148)) (ec99905_10398_1_1557 e))) (ec99905_10398_1_1400 e ec99905_10398_1_53 (ec99905_10398_1_1200 e) (ec99905_10398_1_1235 e) (ec99905_10398_1_1398 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) (Nat.add ec99905_10398_1_457 ec99905_10398_1_523) ec99905_10398_1_144 (ec99905_10398_1_1200 e) (Nat.mul (nat_lit 25000) ec99905_10398_1_190) (ec99905_10398_1_155 ec99905_10398_1_54) (ec99905_10398_1_1417 e ec99905_10398_1_86 ec99905_10398_1_190 (nat_lit 25000) (ec99905_10398_1_1413 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400020)) (ec99905_10398_1_1560 e))) (ec99905_10398_1_1412 e ec99905_10398_1_54 (ec99905_10398_1_1200 e) (ec99905_10398_1_1263 e) (ec99905_10398_1_1416 e)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_1415 e) ec99905_10398_1_457 ec99905_10398_1_523 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_10398_1_1415 e) ec99905_10398_1_150 (ec99905_10398_1_1241 e) ec99905_10398_1_261 ec99905_10398_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_10398_1_1415 e) ec99905_10398_1_86 ec99905_10398_1_182 (nat_lit 100000) (ec99905_10398_1_1412 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400020)) (ec99905_10398_1_1560 e))) (ec99905_10398_1_1413 e ec99905_10398_1_0 (ec99905_10398_1_1241 e) ec99905_10398_1_240 (ec99905_10398_1_1504 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec99905_10398_1_150 (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_10398_1_150 (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) (Nat.add ec99905_10398_1_537 ec99905_10398_1_531) ec99905_10398_1_150 (ec99905_10398_1_491 e) (Nat.mul (nat_lit 100000) ec99905_10398_1_196) (ec99905_10398_1_165 ec99905_10398_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_10398_1_873 e) ec99905_10398_1_86 ec99905_10398_1_196 (nat_lit 100000) (ec99905_10398_1_886 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_10398_1_1369 e))) (ec99905_10398_1_882 e ec99905_10398_1_15 (ec99905_10398_1_491 e) ec99905_10398_1_257 (ec99905_10398_1_1265 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10398_1_873 e) ec99905_10398_1_537 ec99905_10398_1_531 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_873 e) ec99905_10398_1_495 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_10398_1_873 e) ec99905_10398_1_146 (ec99905_10398_1_137 e) ec99905_10398_1_255 ec99905_10398_1_320 (ec99905_10398_1_894 e ec99905_10398_1_86 ec99905_10398_1_174 (nat_lit 100) (ec99905_10398_1_882 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_10398_1_1369 e))) (ec99905_10398_1_886 e ec99905_10398_1_78 (ec99905_10398_1_137 e) (ec99905_10398_1_671 e) (ec99905_10398_1_887 e)) (ec99905_10398_1_1343 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_10398_1_873 e) (ec99905_10398_1_235 e) (ec99905_10398_1_491 e) ec99905_10398_1_361 ec99905_10398_1_271 (ec99905_10398_1_894 e (ec99905_10398_1_137 e) ec99905_10398_1_323 (nat_lit 1000) (ec99905_10398_1_882 e ec99905_10398_1_78 (ec99905_10398_1_137 e) (ec99905_10398_1_671 e) (ec99905_10398_1_887 e))) (ec99905_10398_1_886 e ec99905_10398_1_15 (ec99905_10398_1_491 e) ec99905_10398_1_257 (ec99905_10398_1_1265 e)) (ec99905_10398_1_384 e)))) (ec99905_10398_1_1599 e ec_h0)) (ec99905_10398_1_2231 e ec_h0 h_1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_10398_1_1415 e) (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) ec99905_10398_1_274 ec99905_10398_1_342 (ec99905_10398_1_1412 e ec99905_10398_1_0 (ec99905_10398_1_1241 e) ec99905_10398_1_240 (ec99905_10398_1_1504 e)) (ec99905_10398_1_1417 e (ec99905_10398_1_1200 e) ec99905_10398_1_333 (nat_lit 4) (ec99905_10398_1_1413 e ec99905_10398_1_54 (ec99905_10398_1_1200 e) (ec99905_10398_1_1263 e) (ec99905_10398_1_1416 e))) (ec99905_10398_1_1224 e)))))) (ec99905_10398_1_1404 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_10398_1_1200 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1196 e) ec99905_10398_1_140) ec99905_10398_1_348 ec99905_10398_1_448 (ec99905_10398_1_1405 e (ec99905_10398_1_1200 e) ec99905_10398_1_315 (nat_lit 65536) (ec99905_10398_1_1396 e ec99905_10398_1_53 (ec99905_10398_1_1200 e) (ec99905_10398_1_1235 e) (ec99905_10398_1_1398 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10398_1_1397 e) (ec99905_10398_1_1196 e) ec99905_10398_1_140 ec99905_10398_1_279 ec99905_10398_1_267 (ec99905_10398_1_1396 e ec99905_10398_1_13 (ec99905_10398_1_1192 e) ec99905_10398_1_290 (ec99905_10398_1_1500 e)) (ec99905_10398_1_1410 e (nat_lit 1048576) (ec99905_10398_1_1580 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_10398_1_1192 e)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero h)))))) (ec99905_10398_1_1294 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_156 (nat_lit 0) ec99905_10398_1_284 (ec99905_10398_1_1292 e) (ec99905_10398_1_1285 e ec99905_10398_1_12 ec99905_10398_1_156 ec99905_10398_1_264 (ec99905_10398_1_1462 e)) ec99905_10398_1_295)) (ec99905_10398_1_1290 e ec99905_10398_1_338 ec99905_10398_1_501 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10398_1_1283 e) ec99905_10398_1_247 Bool.true (nat_lit 1637351423) (ec99905_10398_1_1291 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_203 (ec99905_10398_1_1292 e) (ec99905_10398_1_1285 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6549405704)) (ec99905_10398_1_1488 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99905_10398_1_1294 e ec99905_10398_1_156 (ec99905_10398_1_1192 e) ec99905_10398_1_282 ec99905_10398_1_332 (ec99905_10398_1_1289 e ec99905_10398_1_12 ec99905_10398_1_156 ec99905_10398_1_264 (ec99905_10398_1_1462 e)) (ec99905_10398_1_1285 e ec99905_10398_1_64 (ec99905_10398_1_1192 e) ec99905_10398_1_470 (ec99905_10398_1_1287 e)) (ec99905_10398_1_133 (ec99905_10398_1_1184 e) ((ec99905_10398_1_1179 e).2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_10398_1_1184 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq' (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_1184 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_1184 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1184 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_10398_1_1184 e)).1 (ec99905_10398_1_1179 e).1) h))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma alphabet_cost_oai :
    log ((Fintype.card (e.Tile (7*e.frameBound)) ^ e.recipe.length : ℕ) : ℝ)^4 ≤ log e.k := by
  rw [recipe_length]
  have h := e.card_tile (r := 7 * e.frameBound) (by unfold Config.frameBound; positivity)
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) (ec99905_10398_1_2234 e ec_h0 h)))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost_oai
