-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:50:29.45438+00:00
-- url     : https://prove2.me/submissions/8b4b01c7-734d-4023-b035-a604769ad016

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
import Definitions.hex_bc.hex_35.Def_OAIQ841OZ024
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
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
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_b3.hex_b7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_charge_floor_s841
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

local infixl:65 " +ₗ " => RealTerm.add
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = k ⋆ₗ K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

theorem Kproduct (b : Bool) (n k u v : Nat) (e : n.beq (u ^ k * v) = true)
    (p : ((1 : Nat).ble u && (1 : Nat).ble v) = true) :
    K b n 1 = (k ⋆ₗ K b u 1) +ₗ K b v 1 := by
  have hu : 0 < ((u ^ k : Nat):ℝ) := by rw [Nat.cast_pow]; exact pow_pos (pos p).1 _
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Nat.cast_mul, L_mul hu.ne' (pos p).2.ne', Kpow]
  simp [K, RealTerm.add]

theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    l ⋆ₗ L b 2 ≤ d ⋆ₗ K b n 1 ∧
    d ⋆ₗ K b n 1 ≤ u ⋆ₗ L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

end Scale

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

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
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
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_pos : 0 < e.quota := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))).1 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) h))))))) ((by decide +kernel))))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

private theorem ec48820_1754_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.quota_pos e ec_h0

private theorem ec48820_1754_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.charge_floor_s841 e w ec_h0 hw

private theorem ec48820_1754_1_29 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_1754_1_27)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec48820_1754_1_27)) ec48820_1754_1_27) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec48820_1754_1_27

private theorem ec48820_1754_1_36 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec48820_1754_1_35 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48820_1754_1_35 e))) (ec48820_1754_1_35 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec48820_1754_1_35 e)

private theorem ec48820_1754_1_58 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LT.lt Real Real.instLT (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LE.le Real Real.instLE (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_37 e) → @LE.le Real Real.instLE (ec48820_1754_1_37 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_1754_1_22 e w) → @LE.le Real Real.instLE (ec48820_1754_1_22 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_37 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_22 e w)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_37 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_1754_1_22 e w)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)

private theorem ec48820_1754_1_104 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_1754_1_37 e) (ec48820_1754_1_22 e w)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ (ec48820_1754_1_58 e w).1 (ec48820_1754_1_36 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) (ec48820_1754_1_22 e w) (ec48820_1754_1_0 e ec_h0) (ec48820_1754_1_10 e w ec_h0 hw))

private theorem ec48820_1754_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)

private theorem ec48820_1754_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)

private theorem ec48820_1754_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_46 (ec48820_1754_1_156 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)

private theorem ec48820_1754_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)

private theorem ec48820_1754_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec48820_1754_1_161 e w)

private theorem ec48820_1754_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) ec48820_1754_1_12 ec48820_1754_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48820_1754_1_12) (Nat.mul n ec48820_1754_1_49) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_170 e w ec48820_1754_1_12 ec48820_1754_1_49

private theorem ec48820_1754_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_45 (ec48820_1754_1_155 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_45 ec48820_1754_1_8 (ec48820_1754_1_155 e w) (ec48820_1754_1_160 e w)

private theorem ec48820_1754_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_43 (ec48820_1754_1_153 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_43 ec48820_1754_1_7 (ec48820_1754_1_153 e w) (ec48820_1754_1_175 e w)

private theorem ec48820_1754_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_41 (ec48820_1754_1_152 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_41 ec48820_1754_1_6 (ec48820_1754_1_152 e w) (ec48820_1754_1_176 e w)

private theorem ec48820_1754_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_39 (ec48820_1754_1_150 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_39 ec48820_1754_1_4 (ec48820_1754_1_150 e w) (ec48820_1754_1_177 e w)

private theorem ec48820_1754_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_34 (ec48820_1754_1_149 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_34 (ec48820_1754_1_44 e) (ec48820_1754_1_149 e w) (ec48820_1754_1_178 e w)

private theorem ec48820_1754_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_32 (ec48820_1754_1_148 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_32 (ec48820_1754_1_5 e) (ec48820_1754_1_148 e w) (ec48820_1754_1_179 e w)

private theorem ec48820_1754_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_28 (ec48820_1754_1_145 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_28 (ec48820_1754_1_18 e) (ec48820_1754_1_145 e w) (ec48820_1754_1_180 e w)

private theorem ec48820_1754_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_26 (ec48820_1754_1_143 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_26 (ec48820_1754_1_38 e) (ec48820_1754_1_143 e w) (ec48820_1754_1_181 e w)

private theorem ec48820_1754_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_25 (ec48820_1754_1_140 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_25 (ec48820_1754_1_35 e) (ec48820_1754_1_140 e w) (ec48820_1754_1_182 e w)

private theorem ec48820_1754_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) ec48820_1754_1_105 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48820_1754_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_78 ec48820_1754_1_105) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_166 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48820_1754_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) ec48820_1754_1_78 ec48820_1754_1_105 (ec48820_1754_1_167 e w (ec48820_1754_1_38 e) ec48820_1754_1_76 (nat_lit 65536) (ec48820_1754_1_158 e w ec48820_1754_1_26 (ec48820_1754_1_38 e) (ec48820_1754_1_143 e w) (ec48820_1754_1_181 e w)))

private theorem ec48820_1754_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) ec48820_1754_1_17 ec48820_1754_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) (Nat.add ec48820_1754_1_75 ec48820_1754_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_171 e w (ec48820_1754_1_35 e) ec48820_1754_1_17 ec48820_1754_1_75 ec48820_1754_1_56 (ec48820_1754_1_159 e w ec48820_1754_1_25 (ec48820_1754_1_35 e) (ec48820_1754_1_140 e w) (ec48820_1754_1_182 e w))

private theorem ec48820_1754_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (ec48820_1754_1_40 e) ec48820_1754_1_71 → @Eq Real (ec48820_1754_1_40 e) (ec48820_1754_1_35 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_74 ec48820_1754_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w (ec48820_1754_1_35 e) (ec48820_1754_1_40 e) ec48820_1754_1_74 ec48820_1754_1_71 (ec48820_1754_1_158 e w ec48820_1754_1_25 (ec48820_1754_1_35 e) (ec48820_1754_1_140 e w) (ec48820_1754_1_182 e w))

private theorem ec48820_1754_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (ec48820_1754_1_24 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_23 (ec48820_1754_1_24 e w) (ec48820_1754_1_137 e w) (ec48820_1754_1_183 e w)

private theorem ec48820_1754_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_23 (ec48820_1754_1_137 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_23 (ec48820_1754_1_24 e w) (ec48820_1754_1_137 e w) (ec48820_1754_1_183 e w)

private theorem ec48820_1754_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_1754_1_24 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_23 (ec48820_1754_1_24 e w) (ec48820_1754_1_137 e w) (ec48820_1754_1_183 e w)

private theorem ec48820_1754_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_20 (ec48820_1754_1_130 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_20 (ec48820_1754_1_40 e) (ec48820_1754_1_130 e w) (ec48820_1754_1_188 e w)

private theorem ec48820_1754_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (ec48820_1754_1_40 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_20 (ec48820_1754_1_40 e) (ec48820_1754_1_130 e w) (ec48820_1754_1_188 e w)

private theorem ec48820_1754_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_1754_1_40 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_20 (ec48820_1754_1_40 e) (ec48820_1754_1_130 e w) (ec48820_1754_1_188 e w)

private theorem ec48820_1754_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_1754_1_24 e w)) ec48820_1754_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w))) (Nat.add ec48820_1754_1_69 ec48820_1754_1_73) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec48820_1754_1_161 e w) (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w) ec48820_1754_1_69 ec48820_1754_1_73 (ec48820_1754_1_192 e w)

private theorem ec48820_1754_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_19 ec48820_1754_1_108 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_19 (ec48820_1754_1_70 e w) ec48820_1754_1_108 (ec48820_1754_1_190 e w)

private theorem ec48820_1754_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_1754_1_70 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_19 (ec48820_1754_1_70 e w) ec48820_1754_1_108 (ec48820_1754_1_190 e w)

private theorem ec48820_1754_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (ec48820_1754_1_70 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_19 (ec48820_1754_1_70 e w) ec48820_1754_1_108 (ec48820_1754_1_190 e w)

private theorem ec48820_1754_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_5 e) ec48820_1754_1_4) (Nat.add ec48820_1754_1_81 ec48820_1754_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_171 e w (ec48820_1754_1_5 e) ec48820_1754_1_4 ec48820_1754_1_81 ec48820_1754_1_87 (ec48820_1754_1_159 e w ec48820_1754_1_32 (ec48820_1754_1_5 e) (ec48820_1754_1_148 e w) (ec48820_1754_1_179 e w)) (ec48820_1754_1_159 e w ec48820_1754_1_39 ec48820_1754_1_4 (ec48820_1754_1_150 e w) (ec48820_1754_1_177 e w))

private theorem ec48820_1754_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) ec48820_1754_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_16 ec48820_1754_1_27 ec48820_1754_1_95 (ec48820_1754_1_194 e w)

private theorem ec48820_1754_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_1754_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_16 ec48820_1754_1_27 ec48820_1754_1_95 (ec48820_1754_1_194 e w)

private theorem ec48820_1754_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_16 ec48820_1754_1_95 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_16 ec48820_1754_1_27 ec48820_1754_1_95 (ec48820_1754_1_194 e w)

private theorem ec48820_1754_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (ec48820_1754_1_44 e) ec48820_1754_1_85 → @LT.lt Real Real.instLT (ec48820_1754_1_70 e w) (ec48820_1754_1_44 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_67 ec48820_1754_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_166 e w (ec48820_1754_1_70 e w) (ec48820_1754_1_44 e) ec48820_1754_1_67 ec48820_1754_1_85 (ec48820_1754_1_195 e w)

private theorem ec48820_1754_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_11 ec48820_1754_1_53 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_11 ec48820_1754_1_33 ec48820_1754_1_53 (ec48820_1754_1_200 e w)

private theorem ec48820_1754_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_1754_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_11 ec48820_1754_1_33 ec48820_1754_1_53 (ec48820_1754_1_200 e w)

private theorem ec48820_1754_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) ec48820_1754_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_11 ec48820_1754_1_33 ec48820_1754_1_53 (ec48820_1754_1_200 e w)

private theorem ec48820_1754_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) ec48820_1754_1_33 ec48820_1754_1_62 → @Eq Real ec48820_1754_1_33 ec48820_1754_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_64 ec48820_1754_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w ec48820_1754_1_27 ec48820_1754_1_33 ec48820_1754_1_64 ec48820_1754_1_62 (ec48820_1754_1_199 e w)

private theorem ec48820_1754_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_1754_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 ec48820_1754_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w ec48820_1754_1_3 ec48820_1754_1_31 ec48820_1754_1_21 (ec48820_1754_1_202 e w)

private theorem ec48820_1754_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) ec48820_1754_1_3 ec48820_1754_1_21 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_162 e w ec48820_1754_1_3 ec48820_1754_1_31 ec48820_1754_1_21 (ec48820_1754_1_202 e w)

private theorem ec48820_1754_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) ec48820_1754_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 ec48820_1754_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w ec48820_1754_1_3 ec48820_1754_1_31 ec48820_1754_1_21 (ec48820_1754_1_202 e w)

private theorem ec48820_1754_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real ec48820_1754_1_4 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48820_1754_1_14 ec48820_1754_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_86 ec48820_1754_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_164 e w ec48820_1754_1_4 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48820_1754_1_14 ec48820_1754_1_7) ec48820_1754_1_86 ec48820_1754_1_123 (ec48820_1754_1_158 e w ec48820_1754_1_39 ec48820_1754_1_4 (ec48820_1754_1_150 e w) (ec48820_1754_1_177 e w)) (ec48820_1754_1_171 e w ec48820_1754_1_14 ec48820_1754_1_7 ec48820_1754_1_90 ec48820_1754_1_91 (ec48820_1754_1_170 e w ec48820_1754_1_6 ec48820_1754_1_88 (nat_lit 2) (ec48820_1754_1_159 e w ec48820_1754_1_41 ec48820_1754_1_6 (ec48820_1754_1_152 e w) (ec48820_1754_1_176 e w))) (ec48820_1754_1_159 e w ec48820_1754_1_43 ec48820_1754_1_7 (ec48820_1754_1_153 e w) (ec48820_1754_1_175 e w)))

private theorem ec48820_1754_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_86 ec48820_1754_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_209 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48820_1754_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (ec48820_1754_1_18 e) ec48820_1754_1_79 → @LE.le Real Real.instLE ec48820_1754_1_33 (ec48820_1754_1_18 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_60 ec48820_1754_1_79) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_165 e w ec48820_1754_1_33 (ec48820_1754_1_18 e) ec48820_1754_1_60 ec48820_1754_1_79 (ec48820_1754_1_203 e w)

private theorem ec48820_1754_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) ec48820_1754_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_159 e w (nat_lit 1) ec48820_1754_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3459462894000)) (ec48820_1754_1_207 e w)

private theorem ec48820_1754_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_1754_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_158 e w (nat_lit 1) ec48820_1754_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3459462894000)) (ec48820_1754_1_207 e w)

private theorem ec48820_1754_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec48820_1754_1_31) (Nat.mul (nat_lit 595) ec48820_1754_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_170 e w ec48820_1754_1_31 ec48820_1754_1_54 (nat_lit 595) (ec48820_1754_1_208 e w)

private theorem ec48820_1754_1_215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_31)) (Nat.mul (nat_lit 100) ec48820_1754_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_167 e w ec48820_1754_1_31 ec48820_1754_1_55 (nat_lit 100) (ec48820_1754_1_206 e w)

private theorem ec48820_1754_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_136 Bool.false (nat_lit 12799) (ec48820_1754_1_210 e w)

private theorem ec48820_1754_1_217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48820_1754_1_12) (Nat.mul (nat_lit 1048576) ec48820_1754_1_49) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_172 e w (nat_lit 1048576) (ec48820_1754_1_212 e w)

private theorem ec48820_1754_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) (Nat.mul (nat_lit 70) ec48820_1754_1_49) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_172 e w (nat_lit 70) (ec48820_1754_1_212 e w)

private theorem ec48820_1754_1_219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_12)) (Nat.mul (nat_lit 100) ec48820_1754_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_167 e w ec48820_1754_1_12 ec48820_1754_1_50 (nat_lit 100) (ec48820_1754_1_213 e w)

private theorem ec48820_1754_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) ec48820_1754_1_52 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_59 ec48820_1754_1_52) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_166 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) ec48820_1754_1_59 ec48820_1754_1_52 (ec48820_1754_1_215 e w)

private theorem ec48820_1754_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_1754_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add (nat_lit 0) ec48820_1754_1_49) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_166 e w OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_1754_1_12 (nat_lit 0) ec48820_1754_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_1754_1_161 e w)) (ec48820_1754_1_212 e w)

private theorem ec48820_1754_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add (nat_lit 0) ec48820_1754_1_49) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_221 e w OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec48820_1754_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) ec48820_1754_1_27 ec48820_1754_1_65 → @Eq Real ec48820_1754_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_51 ec48820_1754_1_65) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_12) ec48820_1754_1_27 ec48820_1754_1_51 ec48820_1754_1_65 (ec48820_1754_1_219 e w)

private theorem ec48820_1754_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 825438967629)) ec48820_1754_1_57) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_57 Bool.true (nat_lit 825438967629) (ec48820_1754_1_222 e w)

private theorem ec48820_1754_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48820_1754_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec48820_1754_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_97 ec48820_1754_1_61) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_165 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48820_1754_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec48820_1754_1_31) ec48820_1754_1_97 ec48820_1754_1_61 (ec48820_1754_1_167 e w ec48820_1754_1_8 ec48820_1754_1_94 (nat_lit 256) (ec48820_1754_1_158 e w ec48820_1754_1_45 ec48820_1754_1_8 (ec48820_1754_1_155 e w) (ec48820_1754_1_160 e w))) (ec48820_1754_1_214 e w)

private theorem ec48820_1754_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_97 ec48820_1754_1_61) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_225 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec48820_1754_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real (ec48820_1754_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec48820_1754_1_18 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_83 ec48820_1754_1_77) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec48820_1754_1_18 e)) (ec48820_1754_1_38 e) ec48820_1754_1_83 ec48820_1754_1_77 (ec48820_1754_1_167 e w (ec48820_1754_1_18 e) ec48820_1754_1_80 (nat_lit 10) (ec48820_1754_1_158 e w ec48820_1754_1_28 (ec48820_1754_1_18 e) (ec48820_1754_1_145 e w) (ec48820_1754_1_180 e w))) (ec48820_1754_1_159 e w ec48820_1754_1_26 (ec48820_1754_1_38 e) (ec48820_1754_1_143 e w) (ec48820_1754_1_181 e w))

private theorem ec48820_1754_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_83 ec48820_1754_1_77) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_227 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec48820_1754_1_13 e) ec48820_1754_1_9 ((by decide +kernel))).2.2.1

private theorem ec48820_1754_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LE.le Real Real.instLE (ec48820_1754_1_5 e) (ec48820_1754_1_24 e w) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_82 ec48820_1754_1_72) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_165 e w (ec48820_1754_1_5 e) (ec48820_1754_1_24 e w) ec48820_1754_1_82 ec48820_1754_1_72 (ec48820_1754_1_158 e w ec48820_1754_1_32 (ec48820_1754_1_5 e) (ec48820_1754_1_148 e w) (ec48820_1754_1_179 e w)) (ec48820_1754_1_187 e w)

private theorem ec48820_1754_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_82 ec48820_1754_1_72) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_229 e w (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) (ec48820_1754_1_22 e w) (ec48820_1754_1_10 e w ec_h0 hw) (ec48820_1754_1_0 e ec_h0))

private theorem ec48820_1754_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_1754_1_118) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_118 Bool.false (nat_lit 99) (ec48820_1754_1_226 e w)

private theorem ec48820_1754_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real ec48820_1754_1_6 ec48820_1754_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_89 ec48820_1754_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_164 e w ec48820_1754_1_6 ec48820_1754_1_31 ec48820_1754_1_89 ec48820_1754_1_54 (ec48820_1754_1_158 e w ec48820_1754_1_41 ec48820_1754_1_6 (ec48820_1754_1_152 e w) (ec48820_1754_1_176 e w)) (ec48820_1754_1_208 e w)

private theorem ec48820_1754_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_89 ec48820_1754_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_232 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec48820_1754_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real Real.instLT (ec48820_1754_1_70 e w) (ec48820_1754_1_44 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_67 ec48820_1754_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_201 e w (ec48820_1754_1_159 e w ec48820_1754_1_34 (ec48820_1754_1_44 e) (ec48820_1754_1_149 e w) (ec48820_1754_1_178 e w))

private theorem ec48820_1754_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 838860799)) ec48820_1754_1_119) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_119 Bool.false (nat_lit 838860799) (ec48820_1754_1_228 e w)

private theorem ec48820_1754_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_169 e w ec48820_1754_1_115 Bool.false (nat_lit 12799) (ec48820_1754_1_230 e w ec_h0 hw)

private theorem ec48820_1754_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_63 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_120 ec48820_1754_1_63) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_120 ec48820_1754_1_63 Bool.false Bool.true (ec48820_1754_1_231 e w)

private theorem ec48820_1754_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 25599)) ec48820_1754_1_112) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_112 Bool.false (nat_lit 25599) (ec48820_1754_1_233 e w)

private theorem ec48820_1754_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real (ec48820_1754_1_44 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_5 e) ec48820_1754_1_4) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_84 ec48820_1754_1_122) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_164 e w (ec48820_1754_1_44 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_5 e) ec48820_1754_1_4) ec48820_1754_1_84 ec48820_1754_1_122 (ec48820_1754_1_158 e w ec48820_1754_1_34 (ec48820_1754_1_44 e) (ec48820_1754_1_149 e w) (ec48820_1754_1_178 e w)) (ec48820_1754_1_197 e w)

private theorem ec48820_1754_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_84 ec48820_1754_1_122) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_239 e w ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec48820_1754_1_42 e) (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48820_1754_1_27 (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))) ((by decide +kernel))).1 (ec48820_1754_1_0 e ec_h0))

private theorem ec48820_1754_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_138 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_121 ec48820_1754_1_138) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_121 ec48820_1754_1_138 Bool.false Bool.false (ec48820_1754_1_235 e w)

private theorem ec48820_1754_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_125 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_114 ec48820_1754_1_125) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_114 ec48820_1754_1_125 Bool.false Bool.false (ec48820_1754_1_238 e w)

private theorem ec48820_1754_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_133) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_133 Bool.false (nat_lit 12799) (ec48820_1754_1_240 e w ec_h0)

private theorem ec48820_1754_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real (ec48820_1754_1_40 e) (ec48820_1754_1_35 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_74 ec48820_1754_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_186 e w (ec48820_1754_1_191 e w)

private theorem ec48820_1754_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_74 ec48820_1754_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_244 e w (ec48820_1754_1_36 e).2

private theorem ec48820_1754_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LE.le Real Real.instLE ec48820_1754_1_33 (ec48820_1754_1_18 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_60 ec48820_1754_1_79) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_211 e w (ec48820_1754_1_159 e w ec48820_1754_1_28 (ec48820_1754_1_18 e) (ec48820_1754_1_145 e w) (ec48820_1754_1_180 e w))

private theorem ec48820_1754_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_60 ec48820_1754_1_79) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_246 e w (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec48820_1754_1_30 (ec48820_1754_1_13 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0) ec48820_1754_1_29.1)

private theorem ec48820_1754_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_109 Bool.false (nat_lit 12799) (ec48820_1754_1_245 e w)

private theorem ec48820_1754_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w))) (Nat.add ec48820_1754_1_69 ec48820_1754_1_73) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_193 e w (ec48820_1754_1_189 e w)

private theorem ec48820_1754_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 8388607999)) ec48820_1754_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_107 Bool.false (nat_lit 8388607999) (ec48820_1754_1_247 e w ec_h0)

private theorem ec48820_1754_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (ec48820_1754_1_70 e w) ec48820_1754_1_68 → @Eq Real (ec48820_1754_1_70 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_106 ec48820_1754_1_68) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_168 e w (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w)) (ec48820_1754_1_70 e w) ec48820_1754_1_106 ec48820_1754_1_68 (ec48820_1754_1_249 e w)

private theorem ec48820_1754_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_117 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_110 ec48820_1754_1_117) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_110 ec48820_1754_1_117 Bool.false Bool.false (ec48820_1754_1_250 e w ec_h0)

private theorem ec48820_1754_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_1754_1_161 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) (Nat.add ec48820_1754_1_75 ec48820_1754_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_185 e w (ec48820_1754_1_217 e w)

private theorem ec48820_1754_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real ec48820_1754_1_33 ec48820_1754_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_64 ec48820_1754_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_205 e w (ec48820_1754_1_204 e w)

private theorem ec48820_1754_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_64 ec48820_1754_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_254 e w ec48820_1754_1_29.2

private theorem ec48820_1754_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_114 ec48820_1754_1_125) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_242 e w (ec48820_1754_1_169 e w ec48820_1754_1_124 Bool.false (nat_lit 12799) (ec48820_1754_1_164 e w ec48820_1754_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec48820_1754_1_8) ec48820_1754_1_92 ec48820_1754_1_96 (ec48820_1754_1_158 e w ec48820_1754_1_43 ec48820_1754_1_7 (ec48820_1754_1_153 e w) (ec48820_1754_1_175 e w)) (ec48820_1754_1_170 e w ec48820_1754_1_8 ec48820_1754_1_93 (nat_lit 2) (ec48820_1754_1_159 e w ec48820_1754_1_45 ec48820_1754_1_8 (ec48820_1754_1_155 e w) (ec48820_1754_1_160 e w))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))))

private theorem ec48820_1754_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 8388607999)) ec48820_1754_1_101) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_101 Bool.false (nat_lit 8388607999) (ec48820_1754_1_255 e w)

private theorem ec48820_1754_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_141 ec48820_1754_1_139) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_141 ec48820_1754_1_139 Bool.false Bool.false (ec48820_1754_1_256 e w)

private theorem ec48820_1754_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real ec48820_1754_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_51 ec48820_1754_1_65) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_223 e w (ec48820_1754_1_198 e w)

private theorem ec48820_1754_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_51 ec48820_1754_1_65) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_259 e w (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec48820_1754_1_27 ec48820_1754_1_12 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))

private theorem ec48820_1754_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 8388607999)) ec48820_1754_1_99) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_99 Bool.false (nat_lit 8388607999) (ec48820_1754_1_260 e w)

private theorem ec48820_1754_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_111 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_102 ec48820_1754_1_111) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_102 ec48820_1754_1_111 Bool.false Bool.false (ec48820_1754_1_261 e w)

private theorem ec48820_1754_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_1754_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_1754_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_59 ec48820_1754_1_52) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_220 e w (ec48820_1754_1_218 e w)

private theorem ec48820_1754_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_59 ec48820_1754_1_52) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_263 e w OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec48820_1754_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 850)) ec48820_1754_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_98 Bool.true (nat_lit 850) (ec48820_1754_1_264 e w)

private theorem ec48820_1754_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_103 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_100 ec48820_1754_1_103) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_100 ec48820_1754_1_103 Bool.true Bool.false (ec48820_1754_1_265 e w)

private theorem ec48820_1754_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_121 ec48820_1754_1_138) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_241 e w (ec48820_1754_1_216 e w)

private theorem ec48820_1754_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real (ec48820_1754_1_70 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_40 e) (ec48820_1754_1_24 e w)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_106 ec48820_1754_1_68) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_251 e w (ec48820_1754_1_196 e w)

private theorem ec48820_1754_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_106 ec48820_1754_1_68) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_268 e w ((ec48820_1754_1_58 e w).2.2.2.2.2.2.2.2.2.2.1 (ec48820_1754_1_104 e w ec_h0 hw))

private theorem ec48820_1754_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_120 ec48820_1754_1_63) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_237 e w (ec48820_1754_1_224 e w)

private theorem ec48820_1754_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48820_1754_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_1754_1_35 e) ec48820_1754_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_78 ec48820_1754_1_105) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_184 e w (ec48820_1754_1_253 e w)

private theorem ec48820_1754_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_78 ec48820_1754_1_105) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_271 e w ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec48820_1754_1_35 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec48820_1754_1_13 e) ec48820_1754_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5))).1)

private theorem ec48820_1754_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_126) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_169 e w ec48820_1754_1_126 Bool.false (nat_lit 12799) (ec48820_1754_1_269 e w ec_h0 hw)

private theorem ec48820_1754_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_132 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_131 ec48820_1754_1_132) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_131 ec48820_1754_1_132 Bool.true Bool.true (ec48820_1754_1_270 e w)

private theorem ec48820_1754_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.mul (Nat.succ (nat_lit 12799)) ec48820_1754_1_128) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_169 e w ec48820_1754_1_128 Bool.true (nat_lit 12799) (ec48820_1754_1_272 e w)

private theorem ec48820_1754_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_129 ec48820_1754_1_134) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_129 ec48820_1754_1_134 Bool.true Bool.false (ec48820_1754_1_275 e w)

private theorem ec48820_1754_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_110 ec48820_1754_1_117) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_252 e w ec_h0 (ec48820_1754_1_236 e w ec_h0 hw)

private theorem ec48820_1754_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_102 ec48820_1754_1_111) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_262 e w (ec48820_1754_1_248 e w)

private theorem ec48820_1754_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_144 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_135 ec48820_1754_1_144) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_135 ec48820_1754_1_144 Bool.false Bool.false (ec48820_1754_1_278 e w)

private theorem ec48820_1754_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_129 ec48820_1754_1_134) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_276 e w (ec48820_1754_1_243 e w ec_h0)

private theorem ec48820_1754_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_142 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_147 ec48820_1754_1_142) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_147 ec48820_1754_1_142 Bool.true Bool.true (ec48820_1754_1_280 e w ec_h0)

private theorem ec48820_1754_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_100 ec48820_1754_1_103) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_266 e w (ec48820_1754_1_257 e w)

private theorem ec48820_1754_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_141 ec48820_1754_1_139) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_258 e w (ec48820_1754_1_277 e w ec_h0 hw)

private theorem ec48820_1754_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_157 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_151 ec48820_1754_1_157) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) ↦ ec48820_1754_1_163 e w ec48820_1754_1_151 ec48820_1754_1_157 Bool.false Bool.true (ec48820_1754_1_283 e w ec_h0 hw)

private theorem ec48820_1754_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_135 ec48820_1754_1_144) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_279 e w (ec48820_1754_1_267 e w)

private theorem ec48820_1754_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_131 ec48820_1754_1_132) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_274 e w (ec48820_1754_1_282 e w)

private theorem ec48820_1754_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_146 ec48820_1754_1_154) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_146 ec48820_1754_1_154 Bool.true Bool.false (ec48820_1754_1_286 e w)

private theorem ec48820_1754_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_146 ec48820_1754_1_154) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_287 e w (ec48820_1754_1_285 e w)

private theorem ec48820_1754_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) ec48820_1754_1_174 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_1754_1_161 e w) (Nat.add ec48820_1754_1_173 ec48820_1754_1_174) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec48820_1754_1_163 e w ec48820_1754_1_173 ec48820_1754_1_174 Bool.true Bool.true (ec48820_1754_1_288 e w)

private theorem ec48820_1754_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w → Not (@LE.le Real Real.instLE (ec48820_1754_1_42 e) (ec48820_1754_1_66 e w)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hw : @OAI.NumberTheory.Transcendence.Mobile.World.Valid (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) w) (h : Not (@LE.le Real Real.instLE (ec48820_1754_1_42 e) (ec48820_1754_1_66 e w))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 3459462894000) ec48820_1754_1_46 (ec48820_1754_1_156 e w) (Nat.add ec48820_1754_1_173 ec48820_1754_1_174) (ec48820_1754_1_289 e w (ec48820_1754_1_284 e w ec_h0 hw (ec48820_1754_1_281 e w ec_h0 (ec48820_1754_1_163 e w ec48820_1754_1_116 ec48820_1754_1_127 Bool.true Bool.false (ec48820_1754_1_169 e w ec48820_1754_1_113 Bool.true (nat_lit 12799) (ec48820_1754_1_234 e w (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec48820_1754_1_290 e w) (ec48820_1754_1_42 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec48820_1754_1_42 e) (ec48820_1754_1_290 e w) h) (ec48820_1754_1_104 e w ec_h0 hw)))) (ec48820_1754_1_273 e w ec_h0 hw))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma precision_room_s841_oai (hw : w.Valid) : 100 * e.quota ≤ e.stepPrec w.H := by
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec48820_1754_1_42 e) (ec48820_1754_1_66 e w)) (ec48820_1754_1_291 e w ec_h0 hw)))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room_s841_oai
