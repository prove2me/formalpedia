-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2221_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:09:03.118122+00:00
-- url     : https://prove2.me/submissions/4e5a800c-946c-463d-a586-503960290b7c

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
import Definitions.hex_e2.hex_c5.Def_OAIQ841OZ022
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
end Natural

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y

end OAI.NumberTheory.Transcendence.Arith.Scl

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
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large_s841, e.valid.k_ge, e.ellScale_s841.2.2, e.valid.b_pos, e.valid.b_le⟩

/-! ## Rank losses -/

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

private theorem ec99905_10398_1_133 :
    ∀ (y : Real), @LE.le Real Real.instLE ec99905_10398_1_86 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec99905_10398_1_86 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_10398_1_86

private theorem ec99905_10398_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_10398_1_88 e)

private theorem ec99905_10398_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_10398_1_71 (ec99905_10398_1_61 e) (ec99905_10398_1_49 e ec_h0).1

private theorem ec99905_10398_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_145 e ec99905_10398_1_81 ((by decide +kernel))).2

private theorem ec99905_10398_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_369 e).2.1

private theorem ec99905_10398_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_10398_1_143 e) ec99905_10398_1_72 ((by decide +kernel))).2

private theorem ec99905_10398_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_390 e).2.1

private theorem ec99905_10398_1_414 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10398_1_392)) ec99905_10398_1_392) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_10398_1_392

private theorem ec99905_10398_1_417 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10398_1_392)) ec99905_10398_1_392 :=
  ec99905_10398_1_414.2

private theorem ec99905_10398_1_418 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392) :=
  ec99905_10398_1_414.1

private theorem ec99905_10398_1_436 :
    @Eq Real ec99905_10398_1_172 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_10398_1_172 ec99905_10398_1_86 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_10398_1_71)

private theorem ec99905_10398_1_565 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_10398_1_392 ec99905_10398_1_86 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec99905_10398_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)

private theorem ec99905_10398_1_596 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_172 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_436

private theorem ec99905_10398_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (b : Real), (@LE.le Real Real.instLE (ec99905_10398_1_656 e) b → False) → @LT.lt Real Real.instLT b (ec99905_10398_1_656 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_10398_1_656 e)

private theorem ec99905_10398_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_10398_1_643 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_10398_1_643 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_10398_1_643 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_48 (nat_lit 1) (nat_lit 0) (ec99905_10398_1_643 e)

private theorem ec99905_10398_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_88 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_410 (ec99905_10398_1_88 e) ec99905_10398_1_418 (ec99905_10398_1_43 e ec_h0)

private theorem ec99905_10398_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_10398_1_410 (ec99905_10398_1_88 e) (ec99905_10398_1_43 e ec_h0) ec99905_10398_1_418

private theorem ec99905_10398_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 (ec99905_10398_1_143 e) ec99905_10398_1_596 (ec99905_10398_1_367 e ec_h0).1

private theorem ec99905_10398_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_369 e).1 (ec99905_10398_1_771 e ec_h0)

private theorem ec99905_10398_1_1026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_133 (ec99905_10398_1_143 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_61 e)).2 (ec99905_10398_1_908 e ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_10398_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_10398_1_143 e) (ec99905_10398_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_10398_1_61 e) (ec99905_10398_1_23 e) (ec99905_10398_1_49 e ec_h0).2) (ec99905_10398_1_908 e ec_h0)

private theorem ec99905_10398_1_1248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_594 e).1 (ec99905_10398_1_908 e ec_h0) (ec99905_10398_1_915 e ec_h0)

private theorem ec99905_10398_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_594 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_10398_1_1248 e ec_h0)

private theorem ec99905_10398_1_1327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) ec99905_10398_1_375 (ec99905_10398_1_1319 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e)

private theorem ec99905_10398_1_1328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_375 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e)

private theorem ec99905_10398_1_1329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_375 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e)

private theorem ec99905_10398_1_1330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8241876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8241876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8241876) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e)

private theorem ec99905_10398_1_1332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1331 e)

private theorem ec99905_10398_1_1333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1331 e)

private theorem ec99905_10398_1_1335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1331 e)

private theorem ec99905_10398_1_1336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1331 e)

private theorem ec99905_10398_1_1337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1331 e)

private theorem ec99905_10398_1_1338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1331 e)

private theorem ec99905_10398_1_1350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) ec99905_10398_1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1331 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_86)) (Nat.mul n ec99905_10398_1_420) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1336 e ec99905_10398_1_86 ec99905_10398_1_420

private theorem ec99905_10398_1_1351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e)

private theorem ec99905_10398_1_1354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) ec99905_10398_1_403 (ec99905_10398_1_1341 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e)

private theorem ec99905_10398_1_1355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_403 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e)

private theorem ec99905_10398_1_1356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_403 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e)

private theorem ec99905_10398_1_1357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1353 e)

private theorem ec99905_10398_1_1358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1353 e)

private theorem ec99905_10398_1_1359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1353 e)

private theorem ec99905_10398_1_1360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1353 e)

private theorem ec99905_10398_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1353 e)

private theorem ec99905_10398_1_1362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1353 e)

private theorem ec99905_10398_1_1363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1353 e)

private theorem ec99905_10398_1_1364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1353 e)

private theorem ec99905_10398_1_1373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)

private theorem ec99905_10398_1_1374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) ec99905_10398_1_397 (ec99905_10398_1_1349 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)

private theorem ec99905_10398_1_1375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_397 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)

private theorem ec99905_10398_1_1377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8201876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8201876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8201876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_397 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)

private theorem ec99905_10398_1_1378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1376 e)

private theorem ec99905_10398_1_1379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1376 e)

private theorem ec99905_10398_1_1380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1376 e)

private theorem ec99905_10398_1_1381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1376 e)

private theorem ec99905_10398_1_1382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1376 e)

private theorem ec99905_10398_1_1383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1376 e)

private theorem ec99905_10398_1_1384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1376 e)

private theorem ec99905_10398_1_1385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1376 e)

private theorem ec99905_10398_1_1389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) ec99905_10398_1_447 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_86)) (Nat.mul n ec99905_10398_1_447) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1362 e ec99905_10398_1_86 ec99905_10398_1_447

private theorem ec99905_10398_1_1399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) ec99905_10398_1_503 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_86)) (Nat.mul n ec99905_10398_1_503) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1379 e ec99905_10398_1_86 ec99905_10398_1_503

private theorem ec99905_10398_1_1482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) ec99905_10398_1_356 (ec99905_10398_1_1301 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1330 e ec99905_10398_1_356 ec99905_10398_1_433 (ec99905_10398_1_1301 e) (ec99905_10398_1_1327 e)

private theorem ec99905_10398_1_1495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) ec99905_10398_1_378 (ec99905_10398_1_1315 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1351 e ec99905_10398_1_378 ec99905_10398_1_433 (ec99905_10398_1_1315 e) (ec99905_10398_1_1354 e)

private theorem ec99905_10398_1_1497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) ec99905_10398_1_373 (ec99905_10398_1_1320 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1373 e ec99905_10398_1_373 ec99905_10398_1_433 (ec99905_10398_1_1320 e) (ec99905_10398_1_1374 e)

private theorem ec99905_10398_1_1509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) ec99905_10398_1_314 (ec99905_10398_1_1165 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1330 e ec99905_10398_1_314 (ec99905_10398_1_655 e) (ec99905_10398_1_1165 e) (ec99905_10398_1_1482 e)

private theorem ec99905_10398_1_1519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) ec99905_10398_1_345 (ec99905_10398_1_1229 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1351 e ec99905_10398_1_345 (ec99905_10398_1_655 e) (ec99905_10398_1_1229 e) (ec99905_10398_1_1495 e)

private theorem ec99905_10398_1_1553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) ec99905_10398_1_355 (ec99905_10398_1_1261 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1373 e ec99905_10398_1_355 (ec99905_10398_1_655 e) (ec99905_10398_1_1261 e) (ec99905_10398_1_1497 e)

private theorem ec99905_10398_1_1559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) ec99905_10398_1_277 (ec99905_10398_1_1108 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1330 e ec99905_10398_1_277 (ec99905_10398_1_137 e) (ec99905_10398_1_1108 e) (ec99905_10398_1_1509 e)

private theorem ec99905_10398_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_654 (ec99905_10398_1_1563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e)) (ec99905_10398_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_403 ec99905_10398_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1355 e ec99905_10398_1_310 (ec99905_10398_1_137 e) (ec99905_10398_1_1164 e) (ec99905_10398_1_1519 e)

private theorem ec99905_10398_1_1579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) ec99905_10398_1_310 (ec99905_10398_1_1164 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1351 e ec99905_10398_1_310 (ec99905_10398_1_137 e) (ec99905_10398_1_1164 e) (ec99905_10398_1_1519 e)

private theorem ec99905_10398_1_1581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_643 e) ec99905_10398_1_959 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec99905_10398_1_643 e)) (Nat.mul n ec99905_10398_1_959) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_643 e) ec99905_10398_1_959

private theorem ec99905_10398_1_1583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) ec99905_10398_1_337 (ec99905_10398_1_1221 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1373 e ec99905_10398_1_337 (ec99905_10398_1_137 e) (ec99905_10398_1_1221 e) (ec99905_10398_1_1553 e)

private theorem ec99905_10398_1_1584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)) (ec99905_10398_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_397 ec99905_10398_1_337) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1375 e ec99905_10398_1_337 (ec99905_10398_1_137 e) (ec99905_10398_1_1221 e) (ec99905_10398_1_1553 e)

private theorem ec99905_10398_1_1586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) ec99905_10398_1_212 (ec99905_10398_1_985 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1330 e ec99905_10398_1_212 (ec99905_10398_1_502 e) (ec99905_10398_1_985 e) (ec99905_10398_1_1559 e)

private theorem ec99905_10398_1_1590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) ec99905_10398_1_291 (ec99905_10398_1_1058 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1351 e ec99905_10398_1_291 (ec99905_10398_1_502 e) (ec99905_10398_1_1058 e) (ec99905_10398_1_1579 e)

private theorem ec99905_10398_1_1591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) ec99905_10398_1_100 (ec99905_10398_1_778 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1330 e ec99905_10398_1_100 ec99905_10398_1_429 (ec99905_10398_1_778 e) (ec99905_10398_1_1586 e)

private theorem ec99905_10398_1_1592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) ec99905_10398_1_251 (ec99905_10398_1_1114 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1373 e ec99905_10398_1_251 (ec99905_10398_1_502 e) (ec99905_10398_1_1114 e) (ec99905_10398_1_1583 e)

private theorem ec99905_10398_1_1593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) ec99905_10398_1_181 (ec99905_10398_1_910 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1351 e ec99905_10398_1_181 ec99905_10398_1_429 (ec99905_10398_1_910 e) (ec99905_10398_1_1590 e)

private theorem ec99905_10398_1_1594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) ec99905_10398_1_67 ec99905_10398_1_618 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1330 e ec99905_10398_1_67 (ec99905_10398_1_233 e) ec99905_10398_1_618 (ec99905_10398_1_1591 e)

private theorem ec99905_10398_1_1595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) ec99905_10398_1_193 (ec99905_10398_1_1012 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1373 e ec99905_10398_1_193 ec99905_10398_1_429 (ec99905_10398_1_1012 e) (ec99905_10398_1_1592 e)

private theorem ec99905_10398_1_1596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) ec99905_10398_1_26 ec99905_10398_1_465 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1330 e ec99905_10398_1_26 ec99905_10398_1_86 ec99905_10398_1_465 (ec99905_10398_1_1594 e)

private theorem ec99905_10398_1_1597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_375 ec99905_10398_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1328 e ec99905_10398_1_26 ec99905_10398_1_86 ec99905_10398_1_465 (ec99905_10398_1_1594 e)

private theorem ec99905_10398_1_1598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) ec99905_10398_1_125 (ec99905_10398_1_775 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1351 e ec99905_10398_1_125 ec99905_10398_1_156 (ec99905_10398_1_775 e) (ec99905_10398_1_1593 e)

private theorem ec99905_10398_1_1600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) ec99905_10398_1_110 (ec99905_10398_1_913 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1373 e ec99905_10398_1_110 (ec99905_10398_1_233 e) (ec99905_10398_1_913 e) (ec99905_10398_1_1595 e)

private theorem ec99905_10398_1_1601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_397 ec99905_10398_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1377 e ec99905_10398_1_110 (ec99905_10398_1_233 e) (ec99905_10398_1_913 e) (ec99905_10398_1_1595 e)

private theorem ec99905_10398_1_1602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) ec99905_10398_1_77 ec99905_10398_1_626 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1351 e ec99905_10398_1_77 (ec99905_10398_1_233 e) ec99905_10398_1_626 (ec99905_10398_1_1598 e)

private theorem ec99905_10398_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_397 ec99905_10398_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1377 e ec99905_10398_1_59 ec99905_10398_1_86 (ec99905_10398_1_806 e) (ec99905_10398_1_1600 e)

private theorem ec99905_10398_1_1604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) ec99905_10398_1_59 (ec99905_10398_1_806 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1373 e ec99905_10398_1_59 ec99905_10398_1_86 (ec99905_10398_1_806 e) (ec99905_10398_1_1600 e)

private theorem ec99905_10398_1_1605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) ec99905_10398_1_42 ec99905_10398_1_474 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1351 e ec99905_10398_1_42 ec99905_10398_1_86 ec99905_10398_1_474 (ec99905_10398_1_1602 e)

private theorem ec99905_10398_1_1606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_403 ec99905_10398_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1356 e ec99905_10398_1_42 ec99905_10398_1_86 ec99905_10398_1_474 (ec99905_10398_1_1602 e)

private theorem ec99905_10398_1_1607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) ec99905_10398_1_10 (ec99905_10398_1_590 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1373 e ec99905_10398_1_10 ec99905_10398_1_392 (ec99905_10398_1_590 e) (ec99905_10398_1_1604 e)

private theorem ec99905_10398_1_1614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_643 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_641) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e)

private theorem ec99905_10398_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_641 (ec99905_10398_1_1562 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e)

private theorem ec99905_10398_1_1618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_643 e)) (Nat.mul (nat_lit 2) ec99905_10398_1_959) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1581 e (nat_lit 2) (ec99905_10398_1_1614 e)

private theorem ec99905_10398_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_611 (ec99905_10398_1_1558 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e) (ec99905_10398_1_1615 e)

private theorem ec99905_10398_1_1622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add ec99905_10398_1_513 ec99905_10398_1_763) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1337 e ec99905_10398_1_513 ec99905_10398_1_763 Bool.true Bool.true (ec99905_10398_1_1338 e ec99905_10398_1_456 Bool.true (nat_lit 2000068) (ec99905_10398_1_1332 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1331 e)) (ec99905_10398_1_1329 e ec99905_10398_1_26 ec99905_10398_1_86 ec99905_10398_1_465 (ec99905_10398_1_1594 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_10398_1_1332 e ec99905_10398_1_157 ec99905_10398_1_439 ec99905_10398_1_444 ec99905_10398_1_530 (ec99905_10398_1_1350 e (nat_lit 69) (ec99905_10398_1_1597 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1331 e) ec99905_10398_1_429 ec99905_10398_1_482 (nat_lit 100) (ec99905_10398_1_1329 e ec99905_10398_1_100 ec99905_10398_1_429 (ec99905_10398_1_778 e) (ec99905_10398_1_1586 e))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)

private theorem ec99905_10398_1_1624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8201876) ec99905_10398_1_397 (Nat.add (Nat.add ec99905_10398_1_1316 ec99905_10398_1_1419) (Nat.mul (Nat.succ n) (Nat.add (Nat.add ec99905_10398_1_617 ec99905_10398_1_573) (ec99905_10398_1_415 (nat_lit 1)))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)) (Nat.add ec99905_10398_1_1316 ec99905_10398_1_1419) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_522 e) (ec99905_10398_1_870 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e) (Nat.add ec99905_10398_1_1316 ec99905_10398_1_1419) (ec99905_10398_1_522 e) (ec99905_10398_1_870 e) (ec99905_10398_1_415 (nat_lit 1)) (Nat.add ec99905_10398_1_617 ec99905_10398_1_573) (ec99905_10398_1_1375 e (nat_lit 1) (ec99905_10398_1_522 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8201876)) (ec99905_10398_1_1607 e)) (ec99905_10398_1_1381 e (ec99905_10398_1_655 e) ec99905_10398_1_463 ec99905_10398_1_617 ec99905_10398_1_573 (ec99905_10398_1_1377 e ec99905_10398_1_355 (ec99905_10398_1_655 e) (ec99905_10398_1_1261 e) (ec99905_10398_1_1497 e)) (ec99905_10398_1_1379 e ec99905_10398_1_429 ec99905_10398_1_548 (nat_lit 1) (ec99905_10398_1_1377 e ec99905_10398_1_193 ec99905_10398_1_429 (ec99905_10398_1_1012 e) (ec99905_10398_1_1592 e))))

private theorem ec99905_10398_1_1625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8201876) ec99905_10398_1_397 (Nat.add (Nat.add ec99905_10398_1_1316 ec99905_10398_1_1419) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (Nat.add ec99905_10398_1_617 ec99905_10398_1_573) (ec99905_10398_1_415 (nat_lit 1)))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)) (Nat.add ec99905_10398_1_1316 ec99905_10398_1_1419) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_522 e) (ec99905_10398_1_870 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1624 e (nat_lit 99)

private theorem ec99905_10398_1_1626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8201876) ec99905_10398_1_397 (ec99905_10398_1_1349 e)) (Nat.add ec99905_10398_1_1316 ec99905_10398_1_1419) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_522 e) (ec99905_10398_1_870 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1625 e ((by decide +kernel))

private theorem ec99905_10398_1_1632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_871 ec99905_10398_1_563) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1380 e ec99905_10398_1_871 ec99905_10398_1_563 Bool.false Bool.true (ec99905_10398_1_1384 e ec99905_10398_1_843 Bool.false (nat_lit 99) (ec99905_10398_1_1383 e (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) ec99905_10398_1_529 ec99905_10398_1_601 (ec99905_10398_1_1601 e) (ec99905_10398_1_1584 e) (ec99905_10398_1_1044 e ec_h0))) (ec99905_10398_1_1384 e ec99905_10398_1_514 Bool.true (nat_lit 1990068) (ec99905_10398_1_1378 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1376 e)) (ec99905_10398_1_1375 e ec99905_10398_1_59 ec99905_10398_1_86 (ec99905_10398_1_806 e) (ec99905_10398_1_1600 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec99905_10398_1_1640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) ec99905_10398_1_1123 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_1034 ec99905_10398_1_1123) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1380 e ec99905_10398_1_1034 ec99905_10398_1_1123 Bool.true Bool.true (ec99905_10398_1_1632 e ec_h0)

private theorem ec99905_10398_1_1642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add ec99905_10398_1_588 ec99905_10398_1_816) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1360 e ec99905_10398_1_588 ec99905_10398_1_816 Bool.false Bool.true (ec99905_10398_1_1363 e ec99905_10398_1_549 Bool.false (nat_lit 99) (ec99905_10398_1_1357 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_156 (nat_lit 0) ec99905_10398_1_532 (ec99905_10398_1_1364 e) (ec99905_10398_1_1355 e ec99905_10398_1_125 ec99905_10398_1_156 (ec99905_10398_1_775 e) (ec99905_10398_1_1593 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))) (ec99905_10398_1_1358 e ec99905_10398_1_157 ec99905_10398_1_439 ec99905_10398_1_496 ec99905_10398_1_567 (ec99905_10398_1_1389 e (nat_lit 69) (ec99905_10398_1_1606 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1353 e) ec99905_10398_1_429 ec99905_10398_1_556 (nat_lit 100) (ec99905_10398_1_1355 e ec99905_10398_1_181 ec99905_10398_1_429 (ec99905_10398_1_910 e) (ec99905_10398_1_1590 e))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)

private theorem ec99905_10398_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_598 (ec99905_10398_1_1554 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e) (ec99905_10398_1_1619 e)

private theorem ec99905_10398_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add ec99905_10398_1_804 ec99905_10398_1_713) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1337 e ec99905_10398_1_804 ec99905_10398_1_713 Bool.false Bool.false (ec99905_10398_1_1338 e ec99905_10398_1_788 Bool.false (nat_lit 19999) (ec99905_10398_1_1333 e ec99905_10398_1_392 ec99905_10398_1_433 ec99905_10398_1_401 ec99905_10398_1_595 (ec99905_10398_1_1328 e (nat_lit 1) ec99905_10398_1_392 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8241876)) (ec99905_10398_1_1596 e)) (ec99905_10398_1_1329 e ec99905_10398_1_356 ec99905_10398_1_433 (ec99905_10398_1_1301 e) (ec99905_10398_1_1327 e)) ec99905_10398_1_417)) (ec99905_10398_1_1338 e ec99905_10398_1_689 Bool.false (nat_lit 19999) (ec99905_10398_1_1333 e ec99905_10398_1_146 ec99905_10398_1_392 ec99905_10398_1_445 ec99905_10398_1_404 (ec99905_10398_1_1350 e (nat_lit 100) (ec99905_10398_1_1597 e)) (ec99905_10398_1_1329 e (nat_lit 1) ec99905_10398_1_392 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8241876)) (ec99905_10398_1_1596 e)) ec99905_10398_1_565))

private theorem ec99905_10398_1_1654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add ec99905_10398_1_854 ec99905_10398_1_1002) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1337 e ec99905_10398_1_854 ec99905_10398_1_1002 Bool.false Bool.false (ec99905_10398_1_1338 e ec99905_10398_1_829 Bool.false (nat_lit 99) (ec99905_10398_1_1333 e (ec99905_10398_1_232 e) (ec99905_10398_1_502 e) ec99905_10398_1_586 ec99905_10398_1_526 (ec99905_10398_1_1336 e (ec99905_10398_1_137 e) ec99905_10398_1_557 (nat_lit 200) (ec99905_10398_1_1328 e ec99905_10398_1_277 (ec99905_10398_1_137 e) (ec99905_10398_1_1108 e) (ec99905_10398_1_1509 e))) (ec99905_10398_1_1329 e ec99905_10398_1_212 (ec99905_10398_1_502 e) (ec99905_10398_1_985 e) (ec99905_10398_1_1559 e)) (ec99905_10398_1_385 e))) (ec99905_10398_1_1338 e ec99905_10398_1_988 Bool.false (nat_lit 99) (ec99905_10398_1_1333 e (ec99905_10398_1_628 e) (ec99905_10398_1_655 e) ec99905_10398_1_770 ec99905_10398_1_578 (ec99905_10398_1_1335 e (ec99905_10398_1_233 e) (ec99905_10398_1_502 e) ec99905_10398_1_459 ec99905_10398_1_518 (ec99905_10398_1_1328 e ec99905_10398_1_67 (ec99905_10398_1_233 e) ec99905_10398_1_618 (ec99905_10398_1_1591 e)) (ec99905_10398_1_1328 e ec99905_10398_1_212 (ec99905_10398_1_502 e) (ec99905_10398_1_985 e) (ec99905_10398_1_1559 e))) (ec99905_10398_1_1329 e ec99905_10398_1_314 (ec99905_10398_1_655 e) (ec99905_10398_1_1165 e) (ec99905_10398_1_1482 e)) (ec99905_10398_1_1314 e ec_h0)))

private theorem ec99905_10398_1_1655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) ec99905_10398_1_1190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add ec99905_10398_1_1062 ec99905_10398_1_1190) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1337 e ec99905_10398_1_1062 ec99905_10398_1_1190 Bool.false Bool.false (ec99905_10398_1_1653 e)

private theorem ec99905_10398_1_1657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_944 ec99905_10398_1_1045) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1380 e ec99905_10398_1_944 ec99905_10398_1_1045 Bool.false Bool.false (ec99905_10398_1_1384 e ec99905_10398_1_933 Bool.false (nat_lit 19899) (ec99905_10398_1_1383 e ec99905_10398_1_433 (ec99905_10398_1_137 e) ec99905_10398_1_632 ec99905_10398_1_601 (ec99905_10398_1_1377 e ec99905_10398_1_373 ec99905_10398_1_433 (ec99905_10398_1_1320 e) (ec99905_10398_1_1374 e)) (ec99905_10398_1_1584 e) (ec99905_10398_1_773 e ec_h0))) (ec99905_10398_1_1384 e ec99905_10398_1_1032 Bool.false (nat_lit 99) (ec99905_10398_1_1385 e (ec99905_10398_1_628 e) (ec99905_10398_1_655 e) ec99905_10398_1_830 ec99905_10398_1_624 (ec99905_10398_1_1381 e (ec99905_10398_1_233 e) (ec99905_10398_1_502 e) ec99905_10398_1_529 ec99905_10398_1_571 (ec99905_10398_1_1601 e) (ec99905_10398_1_1377 e ec99905_10398_1_251 (ec99905_10398_1_502 e) (ec99905_10398_1_1114 e) (ec99905_10398_1_1583 e))) (ec99905_10398_1_1375 e ec99905_10398_1_355 (ec99905_10398_1_655 e) (ec99905_10398_1_1261 e) (ec99905_10398_1_1497 e)) (ec99905_10398_1_1314 e ec_h0)))

private theorem ec99905_10398_1_1659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_823 ec99905_10398_1_869) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1380 e ec99905_10398_1_823 ec99905_10398_1_869 Bool.true Bool.false (ec99905_10398_1_1378 e ec99905_10398_1_157 ec99905_10398_1_439 ec99905_10398_1_534 ec99905_10398_1_584 (ec99905_10398_1_1399 e (nat_lit 69) (ec99905_10398_1_1603 e)) (ec99905_10398_1_1382 e ec99905_10398_1_429 ec99905_10398_1_555 (nat_lit 100) (ec99905_10398_1_1375 e ec99905_10398_1_193 ec99905_10398_1_429 (ec99905_10398_1_1012 e) (ec99905_10398_1_1592 e))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1) (ec99905_10398_1_1384 e ec99905_10398_1_841 Bool.false (nat_lit 19899) (ec99905_10398_1_1385 e ec99905_10398_1_392 ec99905_10398_1_433 ec99905_10398_1_454 ec99905_10398_1_630 (ec99905_10398_1_1377 e ec99905_10398_1_10 ec99905_10398_1_392 (ec99905_10398_1_590 e) (ec99905_10398_1_1604 e)) (ec99905_10398_1_1375 e ec99905_10398_1_373 ec99905_10398_1_433 (ec99905_10398_1_1320 e) (ec99905_10398_1_1374 e)) ec99905_10398_1_417))

private theorem ec99905_10398_1_1660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add ec99905_10398_1_896 ec99905_10398_1_966) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1337 e ec99905_10398_1_896 ec99905_10398_1_966 Bool.false Bool.true (ec99905_10398_1_1338 e ec99905_10398_1_857 Bool.false (nat_lit 19999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1331 e) ec99905_10398_1_433 (ec99905_10398_1_137 e) ec99905_10398_1_603 ec99905_10398_1_545 (ec99905_10398_1_1328 e ec99905_10398_1_356 ec99905_10398_1_433 (ec99905_10398_1_1301 e) (ec99905_10398_1_1327 e)) (ec99905_10398_1_1329 e ec99905_10398_1_277 (ec99905_10398_1_137 e) (ec99905_10398_1_1108 e) (ec99905_10398_1_1509 e)) (ec99905_10398_1_773 e ec_h0))) (ec99905_10398_1_1622 e)

private theorem ec99905_10398_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) ec99905_10398_1_1334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add ec99905_10398_1_1177 ec99905_10398_1_1334) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1337 e ec99905_10398_1_1177 ec99905_10398_1_1334 Bool.true Bool.false (ec99905_10398_1_1660 e ec_h0)

private theorem ec99905_10398_1_1674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add ec99905_10398_1_852 ec99905_10398_1_755) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1360 e ec99905_10398_1_852 ec99905_10398_1_755 Bool.false Bool.false (ec99905_10398_1_1363 e ec99905_10398_1_826 Bool.false (nat_lit 19899) (ec99905_10398_1_1357 e ec99905_10398_1_392 ec99905_10398_1_433 ec99905_10398_1_419 ec99905_10398_1_633 (ec99905_10398_1_1356 e (nat_lit 1) ec99905_10398_1_392 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8201476)) (ec99905_10398_1_1605 e)) (ec99905_10398_1_1355 e ec99905_10398_1_378 ec99905_10398_1_433 (ec99905_10398_1_1315 e) (ec99905_10398_1_1354 e)) ec99905_10398_1_417)) (ec99905_10398_1_1363 e ec99905_10398_1_728 Bool.false (nat_lit 19899) (ec99905_10398_1_1357 e ec99905_10398_1_146 ec99905_10398_1_392 ec99905_10398_1_476 ec99905_10398_1_427 (ec99905_10398_1_1389 e (nat_lit 100) (ec99905_10398_1_1606 e)) (ec99905_10398_1_1355 e (nat_lit 1) ec99905_10398_1_392 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8201476)) (ec99905_10398_1_1605 e)) ec99905_10398_1_565))

private theorem ec99905_10398_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_574 (ec99905_10398_1_1537 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e) (ec99905_10398_1_1652 e)

private theorem ec99905_10398_1_1680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) ec99905_10398_1_1317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add ec99905_10398_1_1088 ec99905_10398_1_1317) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1360 e ec99905_10398_1_1088 ec99905_10398_1_1317 Bool.false Bool.false (ec99905_10398_1_1674 e)

private theorem ec99905_10398_1_1686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add ec99905_10398_1_1038 ec99905_10398_1_805) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1360 e ec99905_10398_1_1038 ec99905_10398_1_805 Bool.false Bool.false (ec99905_10398_1_1363 e ec99905_10398_1_1029 Bool.false (nat_lit 99) (ec99905_10398_1_1357 e (ec99905_10398_1_628 e) (ec99905_10398_1_655 e) ec99905_10398_1_817 ec99905_10398_1_613 (ec99905_10398_1_1361 e (ec99905_10398_1_233 e) (ec99905_10398_1_502 e) ec99905_10398_1_478 ec99905_10398_1_581 (ec99905_10398_1_1356 e ec99905_10398_1_77 (ec99905_10398_1_233 e) ec99905_10398_1_626 (ec99905_10398_1_1598 e)) (ec99905_10398_1_1356 e ec99905_10398_1_291 (ec99905_10398_1_502 e) (ec99905_10398_1_1058 e) (ec99905_10398_1_1579 e))) (ec99905_10398_1_1355 e ec99905_10398_1_345 (ec99905_10398_1_655 e) (ec99905_10398_1_1229 e) (ec99905_10398_1_1495 e)) (ec99905_10398_1_1314 e ec_h0))) (ec99905_10398_1_1363 e ec99905_10398_1_783 Bool.false (nat_lit 99) (ec99905_10398_1_1359 e ec99905_10398_1_156 (ec99905_10398_1_233 e) ec99905_10398_1_517 ec99905_10398_1_494 (ec99905_10398_1_1356 e ec99905_10398_1_125 ec99905_10398_1_156 (ec99905_10398_1_775 e) (ec99905_10398_1_1593 e)) (ec99905_10398_1_1355 e ec99905_10398_1_77 (ec99905_10398_1_233 e) ec99905_10398_1_626 (ec99905_10398_1_1598 e)) (ec99905_10398_1_1026 e ec_h0)))

private theorem ec99905_10398_1_1697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_789 ec99905_10398_1_791) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1380 e ec99905_10398_1_789 ec99905_10398_1_791 Bool.false Bool.false (ec99905_10398_1_1384 e ec99905_10398_1_761 Bool.false (nat_lit 19899) (ec99905_10398_1_1385 e ec99905_10398_1_146 ec99905_10398_1_392 ec99905_10398_1_516 ec99905_10398_1_446 (ec99905_10398_1_1399 e (nat_lit 100) (ec99905_10398_1_1603 e)) (ec99905_10398_1_1375 e ec99905_10398_1_10 ec99905_10398_1_392 (ec99905_10398_1_590 e) (ec99905_10398_1_1604 e)) ec99905_10398_1_565)) (ec99905_10398_1_1384 e ec99905_10398_1_768 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_10398_1_1376 e) (ec99905_10398_1_522 e) (ec99905_10398_1_301 e) ec99905_10398_1_430 ec99905_10398_1_559 (ec99905_10398_1_1377 e (nat_lit 1) (ec99905_10398_1_522 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8201876)) (ec99905_10398_1_1607 e)) (ec99905_10398_1_1382 e (ec99905_10398_1_233 e) ec99905_10398_1_524 (nat_lit 2) (ec99905_10398_1_1375 e ec99905_10398_1_110 (ec99905_10398_1_233 e) (ec99905_10398_1_913 e) (ec99905_10398_1_1595 e))) (ec99905_10398_1_409 e)))

private theorem ec99905_10398_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_547 (ec99905_10398_1_1513 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e) (ec99905_10398_1_1677 e)

private theorem ec99905_10398_1_1710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) ec99905_10398_1_1322 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_1069 ec99905_10398_1_1322) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1380 e ec99905_10398_1_1069 ec99905_10398_1_1322 Bool.false Bool.false (ec99905_10398_1_1697 e)

private theorem ec99905_10398_1_1711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_923 ec99905_10398_1_1253) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1380 e ec99905_10398_1_923 ec99905_10398_1_1253 Bool.false Bool.false (ec99905_10398_1_1384 e ec99905_10398_1_898 Bool.false (nat_lit 99) (ec99905_10398_1_1385 e (ec99905_10398_1_232 e) (ec99905_10398_1_502 e) ec99905_10398_1_612 ec99905_10398_1_582 (ec99905_10398_1_1379 e (ec99905_10398_1_137 e) ec99905_10398_1_593 (nat_lit 200) (ec99905_10398_1_1377 e ec99905_10398_1_337 (ec99905_10398_1_137 e) (ec99905_10398_1_1221 e) (ec99905_10398_1_1553 e))) (ec99905_10398_1_1375 e ec99905_10398_1_251 (ec99905_10398_1_502 e) (ec99905_10398_1_1114 e) (ec99905_10398_1_1583 e)) (ec99905_10398_1_385 e))) (ec99905_10398_1_1657 e ec_h0)

private theorem ec99905_10398_1_1726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add ec99905_10398_1_1059 ec99905_10398_1_1023) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1360 e ec99905_10398_1_1059 ec99905_10398_1_1023 Bool.true Bool.true (ec99905_10398_1_1360 e ec99905_10398_1_945 ec99905_10398_1_543 Bool.false Bool.true (ec99905_10398_1_1363 e ec99905_10398_1_929 Bool.false (nat_lit 19899) (ec99905_10398_1_1359 e ec99905_10398_1_433 (ec99905_10398_1_137 e) ec99905_10398_1_640 ec99905_10398_1_600 (ec99905_10398_1_1356 e ec99905_10398_1_378 ec99905_10398_1_433 (ec99905_10398_1_1315 e) (ec99905_10398_1_1354 e)) (ec99905_10398_1_1578 e) (ec99905_10398_1_773 e ec_h0))) (ec99905_10398_1_1363 e ec99905_10398_1_479 Bool.true (nat_lit 1990068) (ec99905_10398_1_1358 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_450 (ec99905_10398_1_1364 e) (ec99905_10398_1_1355 e ec99905_10398_1_42 ec99905_10398_1_86 ec99905_10398_1_474 (ec99905_10398_1_1602 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec99905_10398_1_1642 e)

private theorem ec99905_10398_1_1732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) ec99905_10398_1_1406 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add ec99905_10398_1_1302 ec99905_10398_1_1406) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1360 e ec99905_10398_1_1302 ec99905_10398_1_1406 Bool.true Bool.false (ec99905_10398_1_1726 e ec_h0)

private theorem ec99905_10398_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_536 (ec99905_10398_1_1505 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e) (ec99905_10398_1_1705 e)

private theorem ec99905_10398_1_1738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add ec99905_10398_1_924 ec99905_10398_1_1208) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1360 e ec99905_10398_1_924 ec99905_10398_1_1208 Bool.false Bool.false (ec99905_10398_1_1363 e ec99905_10398_1_906 Bool.false (nat_lit 99) (ec99905_10398_1_1357 e (ec99905_10398_1_232 e) (ec99905_10398_1_502 e) ec99905_10398_1_620 ec99905_10398_1_572 (ec99905_10398_1_1362 e (ec99905_10398_1_137 e) ec99905_10398_1_602 (nat_lit 200) (ec99905_10398_1_1356 e ec99905_10398_1_310 (ec99905_10398_1_137 e) (ec99905_10398_1_1164 e) (ec99905_10398_1_1519 e))) (ec99905_10398_1_1355 e ec99905_10398_1_291 (ec99905_10398_1_502 e) (ec99905_10398_1_1058 e) (ec99905_10398_1_1579 e)) (ec99905_10398_1_385 e))) (ec99905_10398_1_1686 e ec_h0)

private theorem ec99905_10398_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_504 (ec99905_10398_1_1503 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e) (ec99905_10398_1_1736 e)

private theorem ec99905_10398_1_1771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add ec99905_10398_1_1062 ec99905_10398_1_1190) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1655 e (ec99905_10398_1_1654 e ec_h0)

private theorem ec99905_10398_1_1775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_1034 ec99905_10398_1_1123) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1640 e ec_h0 (ec99905_10398_1_1659 e)

private theorem ec99905_10398_1_1784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) ec99905_10398_1_1419 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_1316 ec99905_10398_1_1419) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1380 e ec99905_10398_1_1316 ec99905_10398_1_1419 Bool.true Bool.false (ec99905_10398_1_1775 e ec_h0)

private theorem ec99905_10398_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_453 (ec99905_10398_1_1498 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e) (ec99905_10398_1_1761 e)

private theorem ec99905_10398_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_431 (ec99905_10398_1_1492 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e) (ec99905_10398_1_1796 e)

private theorem ec99905_10398_1_1845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_394 (ec99905_10398_1_1478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e) (ec99905_10398_1_1821 e)

private theorem ec99905_10398_1_1868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_371 (ec99905_10398_1_1448 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e) (ec99905_10398_1_1845 e)

private theorem ec99905_10398_1_1886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add ec99905_10398_1_1088 ec99905_10398_1_1317) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1680 e (ec99905_10398_1_1738 e ec_h0)

private theorem ec99905_10398_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_353 (ec99905_10398_1_1347 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e) (ec99905_10398_1_1868 e)

private theorem ec99905_10398_1_1894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_1069 ec99905_10398_1_1322) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1710 e (ec99905_10398_1_1711 e ec_h0)

private theorem ec99905_10398_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_334 (ec99905_10398_1_1324 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_334 (ec99905_10398_1_143 e) (ec99905_10398_1_1324 e) (ec99905_10398_1_1888 e)

private theorem ec99905_10398_1_1911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_334) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_334 (ec99905_10398_1_143 e) (ec99905_10398_1_1324 e) (ec99905_10398_1_1888 e)

private theorem ec99905_10398_1_1914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1331 e) (Nat.add ec99905_10398_1_1177 ec99905_10398_1_1334) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1673 e ec_h0 (ec99905_10398_1_1771 e ec_h0)

private theorem ec99905_10398_1_1934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_656 e) ec99905_10398_1_977 → @LT.lt Real Real.instLT (ec99905_10398_1_143 e) (ec99905_10398_1_656 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_785 ec99905_10398_1_977) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1572 e (ec99905_10398_1_143 e) (ec99905_10398_1_656 e) ec99905_10398_1_785 ec99905_10398_1_977 (ec99905_10398_1_1911 e)

private theorem ec99905_10398_1_1937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_238 (ec99905_10398_1_1125 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_238 (ec99905_10398_1_1068 e) (ec99905_10398_1_1125 e) (ec99905_10398_1_1910 e)

private theorem ec99905_10398_1_1953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_188 (ec99905_10398_1_1020 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_188 (ec99905_10398_1_481 e) (ec99905_10398_1_1020 e) (ec99905_10398_1_1937 e)

private theorem ec99905_10398_1_1954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_188 (ec99905_10398_1_481 e) (ec99905_10398_1_1020 e) (ec99905_10398_1_1937 e)

private theorem ec99905_10398_1_1970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_88 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_113) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_113 (ec99905_10398_1_88 e) (ec99905_10398_1_943 e) (ec99905_10398_1_1953 e)

private theorem ec99905_10398_1_1972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_656 e) ec99905_10398_1_977 → @LT.lt Real Real.instLT (ec99905_10398_1_481 e) (ec99905_10398_1_656 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_753 ec99905_10398_1_977) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1572 e (ec99905_10398_1_481 e) (ec99905_10398_1_656 e) ec99905_10398_1_753 ec99905_10398_1_977 (ec99905_10398_1_1954 e)

private theorem ec99905_10398_1_1981 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_656 e) ec99905_10398_1_977 → @LT.lt Real Real.instLT (ec99905_10398_1_88 e) (ec99905_10398_1_656 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_722 ec99905_10398_1_977) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1572 e (ec99905_10398_1_88 e) (ec99905_10398_1_656 e) ec99905_10398_1_722 ec99905_10398_1_977 (ec99905_10398_1_1970 e)

private theorem ec99905_10398_1_1982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_10398_1_233 e) (ec99905_10398_1_870 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8241876) ec99905_10398_1_375 (ec99905_10398_1_1319 e) (Nat.add ec99905_10398_1_1177 ec99905_10398_1_1334) (ec99905_10398_1_233 e) (ec99905_10398_1_870 e) (ec99905_10398_1_386 ec99905_10398_1_67) (Nat.add ec99905_10398_1_585 ec99905_10398_1_515) (ec99905_10398_1_1329 e ec99905_10398_1_67 (ec99905_10398_1_233 e) ec99905_10398_1_618 (ec99905_10398_1_1591 e)) (ec99905_10398_1_1335 e (ec99905_10398_1_655 e) ec99905_10398_1_463 ec99905_10398_1_585 ec99905_10398_1_515 (ec99905_10398_1_1328 e ec99905_10398_1_314 (ec99905_10398_1_655 e) (ec99905_10398_1_1165 e) (ec99905_10398_1_1482 e)) (ec99905_10398_1_1336 e ec99905_10398_1_429 ec99905_10398_1_480 (nat_lit 1) (ec99905_10398_1_1328 e ec99905_10398_1_100 ec99905_10398_1_429 (ec99905_10398_1_778 e) (ec99905_10398_1_1586 e)))) (nat_lit 99) ((by decide +kernel)) (ec99905_10398_1_1914 e ec_h0)

private theorem ec99905_10398_1_1984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ec99905_10398_1_667 e (ec99905_10398_1_143 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_10398_1_667 e (ec99905_10398_1_143 e)) (ec99905_10398_1_870 e) (ec99905_10398_1_233 e) (ec99905_10398_1_693 e (ec99905_10398_1_143 e) (ec99905_10398_1_1248 e ec_h0)) (ec99905_10398_1_1982 e ec_h0)

private theorem ec99905_10398_1_1985 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_10398_1_143 e) (ec99905_10398_1_656 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_673 e (ec99905_10398_1_143 e) (ec99905_10398_1_1984 e ec_h0)

private theorem ec99905_10398_1_1990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_143 e) (ec99905_10398_1_656 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_785 ec99905_10398_1_977) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1934 e (ec99905_10398_1_1618 e)

private theorem ec99905_10398_1_2009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_481 e) (ec99905_10398_1_656 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_753 ec99905_10398_1_977) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1972 e (ec99905_10398_1_1618 e)

private theorem ec99905_10398_1_2016 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_88 e) (ec99905_10398_1_656 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_722 ec99905_10398_1_977) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1981 e (ec99905_10398_1_1618 e)

private theorem ec99905_10398_1_2027 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1353 e) (Nat.add ec99905_10398_1_1302 ec99905_10398_1_1406) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1732 e ec_h0 (ec99905_10398_1_1886 e ec_h0)

private theorem ec99905_10398_1_2034 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1376 e) (Nat.add ec99905_10398_1_1316 ec99905_10398_1_1419) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1784 e ec_h0 (ec99905_10398_1_1894 e ec_h0)

private theorem ec99905_10398_1_2041 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_10398_1_137 e) (ec99905_10398_1_870 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8201476) ec99905_10398_1_403 (ec99905_10398_1_1341 e) (Nat.add ec99905_10398_1_1302 ec99905_10398_1_1406) (ec99905_10398_1_137 e) (ec99905_10398_1_870 e) ec99905_10398_1_600 (Nat.add ec99905_10398_1_610 ec99905_10398_1_564) (ec99905_10398_1_1578 e) (ec99905_10398_1_1361 e (ec99905_10398_1_655 e) ec99905_10398_1_463 ec99905_10398_1_610 ec99905_10398_1_564 (ec99905_10398_1_1356 e ec99905_10398_1_345 (ec99905_10398_1_655 e) (ec99905_10398_1_1229 e) (ec99905_10398_1_1495 e)) (ec99905_10398_1_1362 e ec99905_10398_1_429 ec99905_10398_1_552 (nat_lit 1) (ec99905_10398_1_1356 e ec99905_10398_1_181 ec99905_10398_1_429 (ec99905_10398_1_910 e) (ec99905_10398_1_1590 e)))) (nat_lit 99) ((by decide +kernel)) (ec99905_10398_1_2027 e ec_h0)

private theorem ec99905_10398_1_2044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ec99905_10398_1_667 e (ec99905_10398_1_88 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_10398_1_667 e (ec99905_10398_1_88 e)) (ec99905_10398_1_870 e) (ec99905_10398_1_137 e) (ec99905_10398_1_693 e (ec99905_10398_1_88 e) (ec99905_10398_1_1248 e ec_h0)) (ec99905_10398_1_2041 e ec_h0)

private theorem ec99905_10398_1_2045 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_10398_1_88 e) (ec99905_10398_1_656 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_673 e (ec99905_10398_1_88 e) (ec99905_10398_1_2044 e ec_h0)

private theorem ec99905_10398_1_2074 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_10398_1_522 e) (ec99905_10398_1_870 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1626 e (ec99905_10398_1_2034 e ec_h0)

private theorem ec99905_10398_1_2076 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ec99905_10398_1_667 e (ec99905_10398_1_481 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_10398_1_667 e (ec99905_10398_1_481 e)) (ec99905_10398_1_870 e) (ec99905_10398_1_522 e) (ec99905_10398_1_693 e (ec99905_10398_1_481 e) (ec99905_10398_1_1248 e ec_h0)) (ec99905_10398_1_2074 e ec_h0)

private theorem ec99905_10398_1_2077 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_10398_1_481 e) (ec99905_10398_1_656 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_673 e (ec99905_10398_1_481 e) (ec99905_10398_1_2076 e ec_h0)

private theorem ec99905_10398_1_2139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_785 ec99905_10398_1_977) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1990 e (ec99905_10398_1_1985 e ec_h0)

private theorem ec99905_10398_1_2143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 319)) ec99905_10398_1_1149) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1149 Bool.true (nat_lit 319) (ec99905_10398_1_2139 e ec_h0)

private theorem ec99905_10398_1_2147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1138 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1161 ec99905_10398_1_1138) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1161 ec99905_10398_1_1138 Bool.true Bool.true (ec99905_10398_1_2143 e ec_h0)

private theorem ec99905_10398_1_2170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_722 ec99905_10398_1_977) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2016 e (ec99905_10398_1_2045 e ec_h0)

private theorem ec99905_10398_1_2173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 319)) ec99905_10398_1_1128) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1128 Bool.true (nat_lit 319) (ec99905_10398_1_2170 e ec_h0)

private theorem ec99905_10398_1_2177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_753 ec99905_10398_1_977) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2009 e (ec99905_10398_1_2077 e ec_h0)

private theorem ec99905_10398_1_2178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 319)) ec99905_10398_1_1133) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1133 Bool.true (nat_lit 319) (ec99905_10398_1_2177 e ec_h0)

private theorem ec99905_10398_1_2181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1346 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1143 ec99905_10398_1_1346) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1143 ec99905_10398_1_1346 Bool.true Bool.true (ec99905_10398_1_2178 e ec_h0)

private theorem ec99905_10398_1_2205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1161 ec99905_10398_1_1138) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2147 e ec_h0 (ec99905_10398_1_2173 e ec_h0)

private theorem ec99905_10398_1_2221_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1143 ec99905_10398_1_1346) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2181 e ec_h0 (ec99905_10398_1_2205 e ec_h0)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2221_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2221_s841_oai
