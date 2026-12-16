-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11018_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:04:07.799658+00:00
-- url     : https://prove2.me/submissions/924018c8-a904-4fd6-853e-de033c4e3abd

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_3c.hex_f0.Def_OAIQ841OZ015
import Definitions.hex_85.hex_5d.Def_OAIQ841OZ018
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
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
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841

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

private theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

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

theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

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

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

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

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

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

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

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
-- module Solutions.OAIQ841OZ.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

private theorem ec53842_526_1_172 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec53842_526_1_176 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_526_1_202 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_176 (nat_lit 0)

private theorem ec53842_526_1_262 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_526_1_64 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_526_1_64

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_367 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_526_1_222 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_370 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_375 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_412 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s ec53842_526_1_222 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_420 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_186 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_440 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s ec53842_526_1_186 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_454 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_462 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_477 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_518 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_626 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s ec53842_526_1_433 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_638 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_664 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_433 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_676 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1076) ec53842_526_1_433 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_750 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_433 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_765 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_520

private theorem ec53842_526_1_1035 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_1045 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_526_1_1053 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec53842_526_1_1035.1

private theorem ec53842_526_1_1372 :
    @LE.le Real Real.instLE ec53842_526_1_1318 ec53842_526_1_1318 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_1318

private theorem ec53842_526_1_1416 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 n x → @LT.lt Real Real.instLT ec53842_526_1_1318 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_1318

private theorem ec53842_526_1_1434 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_1318 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_1318) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_1318) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_1318 (nat_lit 1048576)

private theorem ec53842_526_1_1471 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318 → @LT.lt Real Real.instLT ec53842_526_1_1318 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318

private theorem ec53842_526_1_1493 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_1318

private theorem ec53842_526_1_2061 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_226 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607

private theorem ec53842_526_1_2101 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 ec53842_526_1_226 ec53842_526_1_1607 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607

private theorem ec53842_526_1_2105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_226 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607

private theorem ec53842_526_1_2135 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2045 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2045 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_2045

private theorem ec53842_526_1_2142 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2045 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2045 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_2045

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_526_1_2809 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_2382

private theorem ec53842_526_1_2816 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382 ec53842_526_1_222 ec53842_526_1_2382 :=
  ec53842_526_1_412 ec53842_526_1_2382

private theorem ec53842_526_1_2817 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_2382

private theorem ec53842_526_1_2918 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_491 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2925 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2926 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_491 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2928 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 ec53842_526_1_491 ec53842_526_1_2356 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

private theorem ec53842_526_1_2997 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_2920

private theorem ec53842_526_1_3011 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2920 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2920 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_2920

private theorem ec53842_526_1_3013 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2920 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_2920

private theorem ec53842_526_1_3045 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  ec53842_526_1_375 ec53842_526_1_2687

private theorem ec53842_526_1_3055 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_186 ec53842_526_1_2687 :=
  ec53842_526_1_440 ec53842_526_1_2687

private theorem ec53842_526_1_3056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  ec53842_526_1_454 ec53842_526_1_2687

private theorem ec53842_526_1_3142 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_306 ec53842_526_1_2741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3254 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_377 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

private theorem ec53842_526_1_3462 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 ec53842_526_1_377 ec53842_526_1_3052 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

private theorem ec53842_526_1_3485 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

private theorem ec53842_526_1_3498 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_377 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

private theorem ec53842_526_1_3509 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3460

private theorem ec53842_526_1_3518 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3460 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3460

private theorem ec53842_526_1_3524 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3460

private theorem ec53842_526_1_3629 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 ec53842_526_1_742 ec53842_526_1_3164 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

private theorem ec53842_526_1_3641 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_742 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

private theorem ec53842_526_1_3652 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

private theorem ec53842_526_1_3664 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_742 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

private theorem ec53842_526_1_3671 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3657

private theorem ec53842_526_1_3680 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3657

private theorem ec53842_526_1_3681 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3657

private theorem ec53842_526_1_3684 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3657

private theorem ec53842_526_1_3698 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3657

private theorem ec53842_526_1_3706 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3709 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_433 d) :=
  ec53842_526_1_750 ec53842_526_1_3364

private theorem ec53842_526_1_3726 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3750 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 ec53842_526_1_433 ec53842_526_1_3364 :=
  ec53842_526_1_626 ec53842_526_1_3364

private theorem ec53842_526_1_3755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_444 ec53842_526_1_3360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3763 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 d t :=
  ec53842_526_1_638 ec53842_526_1_3364

private theorem ec53842_526_1_3778 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_433 d) :=
  ec53842_526_1_664 ec53842_526_1_3364

private theorem ec53842_526_1_3780 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3722

private theorem ec53842_526_1_3787 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3775

private theorem ec53842_526_1_3789 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3722

private theorem ec53842_526_1_3796 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3722

private theorem ec53842_526_1_3807 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3775 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3775

private theorem ec53842_526_1_4249 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 ec53842_526_1_101 ec53842_526_1_937 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 ec53842_526_1_101 ec53842_526_1_182 ec53842_526_1_937 ec53842_526_1_2101

private theorem ec53842_526_1_4289 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) ec53842_526_1_897 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335)) (Nat.mul n ec53842_526_1_897) :=
  ec53842_526_1_3684 ec53842_526_1_335 ec53842_526_1_897

private theorem ec53842_526_1_4934 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2382 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_2382 ec53842_526_1_130 ec53842_526_1_1318 ec53842_526_1_1009 ec53842_526_1_2816

private theorem ec53842_526_1_4987 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_226 (nat_lit 1)) :=
  ec53842_526_1_2061 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160564)) ec53842_526_1_4249

private theorem ec53842_526_1_5011 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 ec53842_526_1_223 ec53842_526_1_1597 :=
  ec53842_526_1_2925 ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597 ec53842_526_1_2928

private theorem ec53842_526_1_5108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_926 :=
  ec53842_526_1_462 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5373 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 ec53842_526_1_286 ec53842_526_1_1612 :=
  ec53842_526_1_3485 ec53842_526_1_286 ec53842_526_1_1318 ec53842_526_1_1612 ec53842_526_1_3462

private theorem ec53842_526_1_5457 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 ec53842_526_1_484 ec53842_526_1_2360 :=
  ec53842_526_1_3652 ec53842_526_1_484 ec53842_526_1_173 ec53842_526_1_2360 ec53842_526_1_3629

private theorem ec53842_526_1_5520 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_221 ec53842_526_1_2757 :=
  ec53842_526_1_3746 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755

private theorem ec53842_526_1_5524 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 ec53842_526_1_216 ec53842_526_1_1602 :=
  ec53842_526_1_3763 ec53842_526_1_216 ec53842_526_1_1638 ec53842_526_1_1602 ec53842_526_1_3750

private theorem ec53842_526_1_5583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 ec53842_526_1_11 ec53842_526_1_812 :=
  ec53842_526_1_2925 ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812 ec53842_526_1_5011

private theorem ec53842_526_1_5785 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 ec53842_526_1_0 ec53842_526_1_954 :=
  ec53842_526_1_3485 ec53842_526_1_0 ec53842_526_1_182 ec53842_526_1_954 ec53842_526_1_5373

private theorem ec53842_526_1_5881 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3364 ec53842_526_1_109 ec53842_526_1_928 :=
  ec53842_526_1_3763 ec53842_526_1_109 ec53842_526_1_180 ec53842_526_1_928 ec53842_526_1_5524

private theorem ec53842_526_1_5886 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 ec53842_526_1_285 ec53842_526_1_1603 :=
  ec53842_526_1_3652 ec53842_526_1_285 ec53842_526_1_180 ec53842_526_1_1603 ec53842_526_1_5457

private theorem ec53842_526_1_5929 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_141 ec53842_526_1_887 :=
  ec53842_526_1_3746 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520

private theorem ec53842_526_1_6050 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 ec53842_526_1_147 ec53842_526_1_876 :=
  ec53842_526_1_3652 ec53842_526_1_147 ec53842_526_1_182 ec53842_526_1_876 ec53842_526_1_5886

private theorem ec53842_526_1_6133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_742 (nat_lit 1)) :=
  ec53842_526_1_3641 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400)) ec53842_526_1_6050

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_526_1_6334 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318 (ec53842_526_1_367 ec53842_526_1_2382 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1318 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_2810) (ec53842_526_1_2817 ec53842_526_1_130 ec53842_526_1_1318 ec53842_526_1_1009 ec53842_526_1_2816) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_2810 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_2810 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_2810 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_2810) (ec53842_526_1_2809 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4934) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_2810 ec53842_526_1_512 ec53842_526_1_1318 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_2810 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_2817 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4934)) (ec53842_526_1_2809 ec53842_526_1_130 ec53842_526_1_1318 ec53842_526_1_1009 ec53842_526_1_2816) (ec53842_526_1_1434 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_1318 ec53842_526_1_539 ec53842_526_1_358 ec53842_526_1_1372)).1)))

private theorem ec53842_526_1_6338 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 :=
  ec53842_526_1_420 ec53842_526_1_2687 (Nat.add ec53842_526_1_1044 ec53842_526_1_1525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 (nat_lit 0) ec53842_526_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3044) (ec53842_526_1_3045 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3044 ec53842_526_1_1044 ec53842_526_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3044 ec53842_526_1_653 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3044 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3044) (ec53842_526_1_3056 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_3044 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_661 ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3044 ec53842_526_1_335 ec53842_526_1_418 (nat_lit 2) (ec53842_526_1_3045 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108)) (ec53842_526_1_3056 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) ec53842_526_1_2354))

private theorem ec53842_526_1_6378 :
    @LT.lt Real Real.instLT ec53842_526_1_561 ec53842_526_1_361 :=
  ec53842_526_1_676 ec53842_526_1_3364 (Nat.add ec53842_526_1_2096 ec53842_526_1_2149) ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_942 (Nat.mul (nat_lit 100) ec53842_526_1_821) (ec53842_526_1_3787 ec53842_526_1_335 ec53842_526_1_616 (nat_lit 69) (ec53842_526_1_3709 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5881)) (ec53842_526_1_3807 ec53842_526_1_180 ec53842_526_1_821 (nat_lit 100) (ec53842_526_1_3778 ec53842_526_1_109 ec53842_526_1_180 ec53842_526_1_928 ec53842_526_1_5524)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3775 ec53842_526_1_2096 ec53842_526_1_2149 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3775 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_959 ec53842_526_1_1247 (ec53842_526_1_3807 ec53842_526_1_335 ec53842_526_1_734 (nat_lit 69) (ec53842_526_1_3778 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5881)) (ec53842_526_1_3787 ec53842_526_1_1638 ec53842_526_1_1058 (nat_lit 100) (ec53842_526_1_3709 ec53842_526_1_216 ec53842_526_1_1638 ec53842_526_1_1602 ec53842_526_1_3750)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3775 ec53842_526_1_1883 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_3775 ec53842_526_1_1638 ec53842_526_1_180 ec53842_526_1_1162 ec53842_526_1_991 (ec53842_526_1_3778 ec53842_526_1_216 ec53842_526_1_1638 ec53842_526_1_1602 ec53842_526_1_3750) (ec53842_526_1_3709 ec53842_526_1_109 ec53842_526_1_180 ec53842_526_1_928 ec53842_526_1_5524) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

private theorem ec53842_526_1_6381 :
    @LT.lt Real Real.instLT ec53842_526_1_542 ec53842_526_1_344 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (Nat.add ec53842_526_1_2140 ec53842_526_1_2429) ec53842_526_1_542 ec53842_526_1_344 (Nat.mul (nat_lit 20493) ec53842_526_1_719) (Nat.mul (nat_lit 12800) ec53842_526_1_1212) (ec53842_526_1_3789 ec53842_526_1_335 ec53842_526_1_719 (nat_lit 20493) (ec53842_526_1_3726 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3796 ec53842_526_1_179 ec53842_526_1_1212 (nat_lit 12800) (ec53842_526_1_3706 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3722 ec53842_526_1_2140 ec53842_526_1_2429 Bool.true Bool.false (ec53842_526_1_3780 ec53842_526_1_1891 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3722 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_929 ec53842_526_1_1123 (ec53842_526_1_3796 ec53842_526_1_335 ec53842_526_1_582 (nat_lit 69) (ec53842_526_1_3706 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3789 ec53842_526_1_1638 ec53842_526_1_828 (nat_lit 100) (ec53842_526_1_3726 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)) (ec53842_526_1_3780 ec53842_526_1_2254 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_3722 ec53842_526_1_1808 ec53842_526_1_333 ec53842_526_1_1100 ec53842_526_1_1271 (ec53842_526_1_3796 ec53842_526_1_1638 ec53842_526_1_943 (nat_lit 594) (ec53842_526_1_3706 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) (ec53842_526_1_3789 ec53842_526_1_179 ec53842_526_1_1064 (nat_lit 256) (ec53842_526_1_3726 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) ec53842_526_1_1053)))

private theorem ec53842_526_1_6389 :
    @LT.lt Real Real.instLT ec53842_526_1_542 ec53842_526_1_360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356 (Nat.add ec53842_526_1_2275 ec53842_526_1_2273) ec53842_526_1_542 ec53842_526_1_360 (Nat.mul (nat_lit 20493) ec53842_526_1_731) (Nat.mul (nat_lit 6400) ec53842_526_1_875) (ec53842_526_1_3013 ec53842_526_1_335 ec53842_526_1_731 (nat_lit 20493) (ec53842_526_1_2926 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_526_1_5583)) (ec53842_526_1_2997 ec53842_526_1_173 ec53842_526_1_875 (nat_lit 6400) (ec53842_526_1_2918 ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812 ec53842_526_1_5011)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_2920 ec53842_526_1_2275 ec53842_526_1_2273 Bool.true Bool.false (ec53842_526_1_3011 ec53842_526_1_2052 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_2920 ec53842_526_1_542 ec53842_526_1_344 ec53842_526_1_980 ec53842_526_1_1254 (ec53842_526_1_2997 ec53842_526_1_335 ec53842_526_1_749 (nat_lit 20493) (ec53842_526_1_2918 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_526_1_5583)) (ec53842_526_1_3013 ec53842_526_1_179 ec53842_526_1_1135 (nat_lit 12800) (ec53842_526_1_2926 ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597 ec53842_526_1_2928)) ec53842_526_1_6381)) (ec53842_526_1_3011 ec53842_526_1_2074 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_2920 ec53842_526_1_345 ec53842_526_1_173 ec53842_526_1_1263 ec53842_526_1_860 (ec53842_526_1_2997 ec53842_526_1_179 ec53842_526_1_1168 (nat_lit 2) (ec53842_526_1_2918 ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597 ec53842_526_1_2928)) (ec53842_526_1_2926 ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812 ec53842_526_1_5011) ec53842_526_1_518)))

private theorem ec53842_526_1_6391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3657 (Nat.add ec53842_526_1_2572 ec53842_526_1_4706) (Bool.or Bool.true Bool.true) :=
  ec53842_526_1_3671 ec53842_526_1_2572 ec53842_526_1_4706 Bool.true Bool.true (ec53842_526_1_3680 ec53842_526_1_2331 Bool.true (nat_lit 19199) (ec53842_526_1_3681 ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_1134 ec53842_526_1_1386 (ec53842_526_1_4289 (nat_lit 69) ec53842_526_1_6133) (ec53842_526_1_3698 ec53842_526_1_180 ec53842_526_1_1348 (nat_lit 100) (ec53842_526_1_3664 ec53842_526_1_285 ec53842_526_1_180 ec53842_526_1_1603 ec53842_526_1_5457)) ec53842_526_1_6378)) (ec53842_526_1_3671 ec53842_526_1_2695 ec53842_526_1_3505 Bool.true Bool.false (ec53842_526_1_3680 ec53842_526_1_2452 Bool.true (nat_lit 99) (ec53842_526_1_3681 ec53842_526_1_542 ec53842_526_1_360 ec53842_526_1_1132 ec53842_526_1_1544 (ec53842_526_1_4289 (nat_lit 20493) ec53842_526_1_6133) (ec53842_526_1_3698 ec53842_526_1_173 ec53842_526_1_1431 (nat_lit 6400) (ec53842_526_1_3664 ec53842_526_1_484 ec53842_526_1_173 ec53842_526_1_2360 ec53842_526_1_3629)) ec53842_526_1_6389)) (ec53842_526_1_3680 ec53842_526_1_3375 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_3657 ec53842_526_1_919 ec53842_526_1_182 ec53842_526_1_2589 ec53842_526_1_1084 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 ec53842_526_1_3657 ec53842_526_1_334 ec53842_526_1_173 ec53842_526_1_1481 ec53842_526_1_1440 (ec53842_526_1_3684 ec53842_526_1_180 ec53842_526_1_1295 (nat_lit 3) (ec53842_526_1_3641 ec53842_526_1_285 ec53842_526_1_180 ec53842_526_1_1603 ec53842_526_1_5457)) (ec53842_526_1_3641 ec53842_526_1_484 ec53842_526_1_173 ec53842_526_1_2360 ec53842_526_1_3629)) (ec53842_526_1_3664 ec53842_526_1_147 ec53842_526_1_182 ec53842_526_1_876 ec53842_526_1_5886) ec53842_526_1_1045)))

private theorem ec53842_526_1_6397 :
    @LT.lt Real Real.instLT ec53842_526_1_526 ec53842_526_1_331 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164 (Nat.add ec53842_526_1_2572 ec53842_526_1_4706) ec53842_526_1_526 ec53842_526_1_331 (Nat.mul (nat_lit 33741) ec53842_526_1_855) (Nat.mul (nat_lit 6400) ec53842_526_1_1198) (ec53842_526_1_3698 ec53842_526_1_335 ec53842_526_1_855 (nat_lit 33741) (ec53842_526_1_3664 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400)) ec53842_526_1_6050)) (ec53842_526_1_3684 ec53842_526_1_182 ec53842_526_1_1198 (nat_lit 6400) (ec53842_526_1_3641 ec53842_526_1_147 ec53842_526_1_182 ec53842_526_1_876 ec53842_526_1_5886)) (nat_lit 99) (@Eq.refl Bool Bool.true) ec53842_526_1_6391

private theorem ec53842_526_1_6399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 (Nat.add ec53842_526_1_696 ec53842_526_1_900) Bool.true :=
  ec53842_526_1_2142 ec53842_526_1_526 ec53842_526_1_331 ec53842_526_1_696 ec53842_526_1_900 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_2045 ec53842_526_1_335 ec53842_526_1_489 (nat_lit 33741) (ec53842_526_1_2105 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160564)) ec53842_526_1_4249)) (ec53842_526_1_2135 ec53842_526_1_182 ec53842_526_1_622 (nat_lit 6400) (ec53842_526_1_2061 ec53842_526_1_101 ec53842_526_1_182 ec53842_526_1_937 ec53842_526_1_2101)) ec53842_526_1_6397

private theorem ec53842_526_1_6400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 ec53842_526_1_1033 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 (Nat.add ec53842_526_1_1677 ec53842_526_1_1033) (Bool.or Bool.true Bool.true) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_2045 ec53842_526_1_1677 ec53842_526_1_1033 Bool.true Bool.true ec53842_526_1_6399

private theorem ec53842_526_1_6401 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_2045 (Nat.add ec53842_526_1_1677 ec53842_526_1_1033) (Bool.or Bool.true Bool.true) :=
  ec53842_526_1_6400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_2045 ec53842_526_1_700 Bool.true (nat_lit 8140) (ec53842_526_1_2142 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_2045) ec53842_526_1_4987 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec53842_526_1_6403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.add ec53842_526_1_994 ec53842_526_1_1133) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3460 ec53842_526_1_526 ec53842_526_1_331 ec53842_526_1_994 ec53842_526_1_1133 (ec53842_526_1_3509 ec53842_526_1_335 ec53842_526_1_688 (nat_lit 33741) (ec53842_526_1_3448 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464)) ec53842_526_1_5785)) (ec53842_526_1_3518 ec53842_526_1_182 ec53842_526_1_893 (nat_lit 6400) (ec53842_526_1_3498 ec53842_526_1_0 ec53842_526_1_182 ec53842_526_1_954 ec53842_526_1_5373)) ec53842_526_1_6397

private theorem ec53842_526_1_6406 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.mul (Nat.succ (nat_lit 1048575)) ec53842_526_1_1942) Bool.true :=
  ec53842_526_1_3524 ec53842_526_1_1942 Bool.true (nat_lit 1048575) ec53842_526_1_6403

private theorem ec53842_526_1_6407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 ec53842_526_1_2268 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.add ec53842_526_1_2138 ec53842_526_1_2268) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3460 ec53842_526_1_2138 ec53842_526_1_2268 Bool.true Bool.false ec53842_526_1_6406

private theorem ec53842_526_1_6409 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec53842_526_1_335) ec53842_526_1_182 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607 (Nat.add ec53842_526_1_1677 ec53842_526_1_1033) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec53842_526_1_335) ec53842_526_1_182 (Nat.mul (nat_lit 4) ec53842_526_1_397) (ec53842_526_1_319 ec53842_526_1_101) (ec53842_526_1_2135 ec53842_526_1_335 ec53842_526_1_397 (nat_lit 4) ec53842_526_1_4987) (ec53842_526_1_2105 ec53842_526_1_101 ec53842_526_1_182 ec53842_526_1_937 ec53842_526_1_2101) (nat_lit 6399) (@Eq.refl Bool Bool.true) ec53842_526_1_6401

private theorem ec53842_526_1_6410 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_182) :=
  ec53842_526_1_172 (nat_lit 2) (nat_lit 0) ec53842_526_1_335 ec53842_526_1_182 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 ec53842_526_1_6409

private theorem ec53842_526_1_6413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3460 (Nat.add ec53842_526_1_2138 ec53842_526_1_2268) (Bool.or Bool.true Bool.false) :=
  ec53842_526_1_6407 (ec53842_526_1_3524 ec53842_526_1_2120 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_3460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_182) ec53842_526_1_1318 ec53842_526_1_1118 ec53842_526_1_1105 (ec53842_526_1_3509 ec53842_526_1_182 ec53842_526_1_976 (nat_lit 1048576) (ec53842_526_1_3448 ec53842_526_1_0 ec53842_526_1_182 ec53842_526_1_954 ec53842_526_1_5373)) (ec53842_526_1_3498 ec53842_526_1_286 ec53842_526_1_1318 ec53842_526_1_1612 ec53842_526_1_3462) (ec53842_526_1_1434 ec53842_526_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_1318 ec53842_526_1_539 ec53842_526_1_358 ec53842_526_1_1372)).1))

private theorem ec53842_526_1_6417 :
    @LT.lt Real Real.instLT ec53842_526_1_553 ec53842_526_1_1461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052 (Nat.add ec53842_526_1_2138 ec53842_526_1_2268) ec53842_526_1_553 ec53842_526_1_1461 (Nat.mul (nat_lit 138203136) ec53842_526_1_619) (Nat.mul (nat_lit 25) ec53842_526_1_1224) (ec53842_526_1_3518 ec53842_526_1_335 ec53842_526_1_619 (nat_lit 138203136) (ec53842_526_1_3498 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464)) ec53842_526_1_5785)) (ec53842_526_1_3509 ec53842_526_1_1318 ec53842_526_1_1224 (nat_lit 25) (ec53842_526_1_3448 ec53842_526_1_286 ec53842_526_1_1318 ec53842_526_1_1612 ec53842_526_1_3462)) (nat_lit 255) (@Eq.refl Bool Bool.true) ec53842_526_1_6413

private theorem ec53842_526_1_6487 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_271 ec53842_526_1_1809 ec53842_526_1_2188) (ec53842_526_1_271 ec53842_526_1_1771 ec53842_526_1_2160)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.2.1.1.1

private theorem ec53842_526_1_6507 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ @Fintype.card_pos b inst inst_1

private theorem ec53842_526_1_6546 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6456 s)).2

private theorem ec53842_526_1_6628 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6546 s).1 ec53842_526_1_6338

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_7075 :
    ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_560 (ec53842_526_1_6519 b inst)) (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_526_1_560 (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_526_1_244)

private theorem ec53842_526_1_7088 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LT.lt Real Real.instLT (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6646 b inst) → @LE.le Real Real.instLE (ec53842_526_1_6646 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6646 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6513 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6646 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6513 s)))))))))))))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6646 b inst) (ec53842_526_1_6513 s)

private theorem ec53842_526_1_7141 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_1505 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @id (ec53842_526_1_1505 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_1771 ec53842_526_1_2160 s (ec53842_526_1_6487 s genericMarker).2)

private theorem ec53842_526_1_7218 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_465 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

private theorem ec53842_526_1_7225 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

private theorem ec53842_526_1_7229 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) ec53842_526_1_465 (ec53842_526_1_7104 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

private theorem ec53842_526_1_7231 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) ec53842_526_1_663 (ec53842_526_1_7101 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

private theorem ec53842_526_1_7238 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_465 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

private theorem ec53842_526_1_7242 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_663 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

private theorem ec53842_526_1_7243 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

private theorem ec53842_526_1_7262 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_663 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

private theorem ec53842_526_1_7268 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7261 s)

private theorem ec53842_526_1_7274 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7276 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7285 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7288 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7261 s)

private theorem ec53842_526_1_7293 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7261 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7261 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7261 s)

private theorem ec53842_526_1_7295 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7239 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7319 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7239 s)

private theorem ec53842_526_1_7334 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1493 (nat_lit 2) (ec53842_526_1_140 s) (ec53842_526_1_7141 s genericMarker)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7486 :
    ∀ (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_269 d) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)

private theorem ec53842_526_1_7487 :
    ∀ (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) ec53842_526_1_269 (ec53842_526_1_7381 b inst) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)

private theorem ec53842_526_1_7497 :
    ∀ (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_269 d) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)

private theorem ec53842_526_1_7526 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_1318 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1493 (nat_lit 1) (ec53842_526_1_6523 s) (ec53842_526_1_7334 s genericMarker)

private theorem ec53842_526_1_7571 :
    ∀ (b : Type) (inst : Fintype b), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6646 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 200) (ec53842_526_1_6519 b inst))) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec53842_526_1_6646 b inst) (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 0) (ec53842_526_1_7075 b inst)

private theorem ec53842_526_1_7604 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6519 b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_558 (ec53842_526_1_6519 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_558 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_526_1_558 ec53842_526_1_335 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_526_1_303))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_526_1_303 (ec53842_526_1_6459 b inst) (ec53842_526_1_6507 b inst inst_1)).1

private theorem ec53842_526_1_7785 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) ec53842_526_1_378 ec53842_526_1_3525 :=
  fun (s : Nat) ↦ ec53842_526_1_7225 s ec53842_526_1_378 (ec53842_526_1_6814 s) ec53842_526_1_3525 (ec53842_526_1_7231 s)

private theorem ec53842_526_1_7788 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) ec53842_526_1_311 ec53842_526_1_2287 :=
  fun (s : Nat) ↦ ec53842_526_1_7243 s ec53842_526_1_311 (ec53842_526_1_6814 s) ec53842_526_1_2287 (ec53842_526_1_7229 s)

private theorem ec53842_526_1_7986 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) ec53842_526_1_267 ec53842_526_1_1865 :=
  fun (s : Nat) ↦ ec53842_526_1_7225 s ec53842_526_1_267 ec53842_526_1_1638 ec53842_526_1_1865 (ec53842_526_1_7785 s)

private theorem ec53842_526_1_7995 :
    ∀ (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) ec53842_526_1_146 (ec53842_526_1_6955 b inst) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) ec53842_526_1_146 (ec53842_526_1_6646 b inst) (ec53842_526_1_6955 b inst) (ec53842_526_1_7487 b inst)

private theorem ec53842_526_1_8001 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) ec53842_526_1_18 ec53842_526_1_983 :=
  fun (s : Nat) ↦ ec53842_526_1_7243 s ec53842_526_1_18 ec53842_526_1_1318 ec53842_526_1_983 (ec53842_526_1_7788 s)

private theorem ec53842_526_1_8195 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) ec53842_526_1_35 ec53842_526_1_852 :=
  fun (s : Nat) ↦ ec53842_526_1_7225 s ec53842_526_1_35 ec53842_526_1_513 ec53842_526_1_852 (ec53842_526_1_7986 s)

private theorem ec53842_526_1_8409 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_663 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7262 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440)) (ec53842_526_1_8195 s)

private theorem ec53842_526_1_9082 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) d t :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

private theorem ec53842_526_1_9083 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

private theorem ec53842_526_1_9085 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 d) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

private theorem ec53842_526_1_9086 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 d) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

private theorem ec53842_526_1_9088 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9089 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9091 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9092 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9093 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9094 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9095 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_9084 s p b inst)

private theorem ec53842_526_1_9099 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) ec53842_526_1_4714 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_1638)) (Nat.mul n ec53842_526_1_4714) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst ec53842_526_1_1638 ec53842_526_1_4714

private theorem ec53842_526_1_9350 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4383 (ec53842_526_1_9080 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4383 ec53842_526_1_364 (ec53842_526_1_9080 s p b inst) (ec53842_526_1_9083 s p b inst)

private theorem ec53842_526_1_9434 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_1471 (ec53842_526_1_6726 s) ec53842_526_1_6334 (ec53842_526_1_1416 (nat_lit 1) (ec53842_526_1_6726 s) (ec53842_526_1_7526 s genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s) (Nat.add ec53842_526_1_3570 ec53842_526_1_3581) ec53842_526_1_2433 (ec53842_526_1_6814 s) (Nat.add ec53842_526_1_1226 ec53842_526_1_1454) (ec53842_526_1_757 ec53842_526_1_378) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7239 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1226 ec53842_526_1_1454 (ec53842_526_1_7262 s ec53842_526_1_35 ec53842_526_1_513 ec53842_526_1_852 (ec53842_526_1_7986 s)) (ec53842_526_1_7319 s ec53842_526_1_1638 ec53842_526_1_1279 (nat_lit 64) (ec53842_526_1_7262 s ec53842_526_1_267 ec53842_526_1_1638 ec53842_526_1_1865 (ec53842_526_1_7785 s)))) (ec53842_526_1_7242 s ec53842_526_1_378 (ec53842_526_1_6814 s) ec53842_526_1_3525 (ec53842_526_1_7231 s)) (nat_lit 249) (@Eq.refl Bool Bool.true) (ec53842_526_1_7276 s ec53842_526_1_3570 ec53842_526_1_3581 Bool.true Bool.true (ec53842_526_1_7276 s ec53842_526_1_1503 ec53842_526_1_2565 Bool.false Bool.true (ec53842_526_1_7285 s ec53842_526_1_1320 Bool.false (nat_lit 249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7239 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1071 (nat_lit 0) (ec53842_526_1_7242 s ec53842_526_1_35 ec53842_526_1_513 ec53842_526_1_852 (ec53842_526_1_7986 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7239 s)) ec53842_526_1_1048)) (ec53842_526_1_7285 s ec53842_526_1_2377 Bool.true (nat_lit 1599) (ec53842_526_1_7295 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1404 ec53842_526_1_1107 (ec53842_526_1_7274 s ec53842_526_1_1638 ec53842_526_1_1321 (nat_lit 10) (ec53842_526_1_7242 s ec53842_526_1_267 ec53842_526_1_1638 ec53842_526_1_1865 (ec53842_526_1_7785 s))) (ec53842_526_1_7319 s ec53842_526_1_335 ec53842_526_1_790 (nat_lit 7) (ec53842_526_1_8409 s)) ec53842_526_1_6331))) (ec53842_526_1_7276 s ec53842_526_1_2692 ec53842_526_1_1366 Bool.true Bool.true (ec53842_526_1_7285 s ec53842_526_1_2451 Bool.true (nat_lit 9) (ec53842_526_1_7295 s ec53842_526_1_553 (ec53842_526_1_7004 s) ec53842_526_1_1160 ec53842_526_1_1556 (ec53842_526_1_7274 s ec53842_526_1_335 ec53842_526_1_1002 (nat_lit 138203136) (ec53842_526_1_7242 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440)) (ec53842_526_1_8195 s))) (ec53842_526_1_7319 s (ec53842_526_1_6814 s) ec53842_526_1_1477 (nat_lit 25) (ec53842_526_1_7262 s ec53842_526_1_378 (ec53842_526_1_6814 s) ec53842_526_1_3525 (ec53842_526_1_7231 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s) (Nat.add ec53842_526_1_1959 ec53842_526_1_2131) ec53842_526_1_553 (ec53842_526_1_7004 s) (Nat.mul (nat_lit 138203136) ec53842_526_1_687) (Nat.mul (nat_lit 25) ec53842_526_1_1125) (ec53842_526_1_7288 s ec53842_526_1_335 ec53842_526_1_687 (nat_lit 138203136) (ec53842_526_1_7218 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744)) (ec53842_526_1_8001 s))) (ec53842_526_1_7268 s (ec53842_526_1_6814 s) ec53842_526_1_1125 (nat_lit 25) (ec53842_526_1_7238 s ec53842_526_1_311 (ec53842_526_1_6814 s) ec53842_526_1_2287 (ec53842_526_1_7229 s))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7261 s) ec53842_526_1_1959 ec53842_526_1_2131 Bool.true Bool.true (ec53842_526_1_7293 s ec53842_526_1_553 ec53842_526_1_1461 ec53842_526_1_945 ec53842_526_1_1199 (ec53842_526_1_7268 s ec53842_526_1_335 ec53842_526_1_648 (nat_lit 138203136) (ec53842_526_1_7238 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744)) (ec53842_526_1_8001 s))) (ec53842_526_1_7288 s ec53842_526_1_1318 ec53842_526_1_888 (nat_lit 25) (ec53842_526_1_7218 s ec53842_526_1_18 ec53842_526_1_1318 ec53842_526_1_983 (ec53842_526_1_7788 s))) ec53842_526_1_6417) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7261 s) ec53842_526_1_1986 Bool.true (nat_lit 24) (ec53842_526_1_7293 s ec53842_526_1_1318 (ec53842_526_1_6814 s) ec53842_526_1_848 ec53842_526_1_1203 (ec53842_526_1_7238 s ec53842_526_1_18 ec53842_526_1_1318 ec53842_526_1_983 (ec53842_526_1_7788 s)) (ec53842_526_1_7218 s ec53842_526_1_311 (ec53842_526_1_6814 s) ec53842_526_1_2287 (ec53842_526_1_7229 s)) (ec53842_526_1_1416 (nat_lit 0) (ec53842_526_1_6814 s) (ec53842_526_1_1493 (nat_lit 0) (ec53842_526_1_6726 s) (ec53842_526_1_7526 s genericMarker))))))))) (ec53842_526_1_7285 s ec53842_526_1_1143 Bool.true (nat_lit 1382020159) (ec53842_526_1_7295 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_790 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7239 s)) (ec53842_526_1_8409 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))

private theorem ec53842_526_1_9489 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4340 (ec53842_526_1_9073 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4340 (ec53842_526_1_6987 s p) (ec53842_526_1_9073 s p b inst) (ec53842_526_1_9350 s p b inst)

private theorem ec53842_526_1_9543 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4288 (ec53842_526_1_9064 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4288 (ec53842_526_1_6922 s p) (ec53842_526_1_9064 s p b inst) (ec53842_526_1_9489 s p b inst)

private theorem ec53842_526_1_9583 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4214 (ec53842_526_1_9062 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4214 (ec53842_526_1_6721 s) (ec53842_526_1_9062 s p b inst) (ec53842_526_1_9543 s p b inst)

private theorem ec53842_526_1_9616 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4154 (ec53842_526_1_9059 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4154 (ec53842_526_1_6728 s) (ec53842_526_1_9059 s p b inst) (ec53842_526_1_9583 s p b inst)

private theorem ec53842_526_1_9655 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4084 (ec53842_526_1_9056 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4084 (ec53842_526_1_6646 b inst) (ec53842_526_1_9056 s p b inst) (ec53842_526_1_9616 s p b inst)

private theorem ec53842_526_1_9686 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_4048 (ec53842_526_1_9048 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_4048 (ec53842_526_1_6932 s) (ec53842_526_1_9048 s p b inst) (ec53842_526_1_9655 s p b inst)

private theorem ec53842_526_1_9708 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3954 (ec53842_526_1_9039 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3954 (ec53842_526_1_7346 s p) (ec53842_526_1_9039 s p b inst) (ec53842_526_1_9686 s p b inst)

private theorem ec53842_526_1_9717 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3901 (ec53842_526_1_9035 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3901 (ec53842_526_1_6789 s) (ec53842_526_1_9035 s p b inst) (ec53842_526_1_9708 s p b inst)

private theorem ec53842_526_1_9724 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3855 (ec53842_526_1_9033 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3855 ec53842_526_1_1804 (ec53842_526_1_9033 s p b inst) (ec53842_526_1_9717 s p b inst)

private theorem ec53842_526_1_9731 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3700 (ec53842_526_1_9021 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3700 (ec53842_526_1_7172 s b inst) (ec53842_526_1_9021 s p b inst) (ec53842_526_1_9724 s p b inst)

private theorem ec53842_526_1_9741 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3653 (ec53842_526_1_9012 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3653 (ec53842_526_1_6803 b inst) (ec53842_526_1_9012 s p b inst) (ec53842_526_1_9731 s p b inst)

private theorem ec53842_526_1_9830 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3539 (ec53842_526_1_8967 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3539 (ec53842_526_1_7156 s b inst) (ec53842_526_1_8967 s p b inst) (ec53842_526_1_9741 s p b inst)

private theorem ec53842_526_1_9918 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3453 (ec53842_526_1_8947 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3453 (ec53842_526_1_6753 s) (ec53842_526_1_8947 s p b inst) (ec53842_526_1_9830 s p b inst)

private theorem ec53842_526_1_10013 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3398 (ec53842_526_1_8935 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3398 (ec53842_526_1_6569 b inst) (ec53842_526_1_8935 s p b inst) (ec53842_526_1_9918 s p b inst)

private theorem ec53842_526_1_10119 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3281 (ec53842_526_1_8931 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3281 (ec53842_526_1_6483 s) (ec53842_526_1_8931 s p b inst) (ec53842_526_1_10013 s p b inst)

private theorem ec53842_526_1_10162 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3208 (ec53842_526_1_8913 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3208 (ec53842_526_1_7347 s p) (ec53842_526_1_8913 s p b inst) (ec53842_526_1_10119 s p b inst)

private theorem ec53842_526_1_10204 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6885 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_3092) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_3092 (ec53842_526_1_6885 b inst) (ec53842_526_1_8903 s p b inst) (ec53842_526_1_10162 s p b inst)

private theorem ec53842_526_1_10205 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3092 (ec53842_526_1_8903 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3092 (ec53842_526_1_6885 b inst) (ec53842_526_1_8903 s p b inst) (ec53842_526_1_10162 s p b inst)

private theorem ec53842_526_1_10219 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6728 s) ec53842_526_1_5425 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s)) (Nat.add ec53842_526_1_5186 ec53842_526_1_5425) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9089 s p b inst (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s) ec53842_526_1_5186 ec53842_526_1_5425 (ec53842_526_1_10204 s p b inst)

private theorem ec53842_526_1_10230 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_3022 (ec53842_526_1_8893 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_3022 (ec53842_526_1_6679 s) (ec53842_526_1_8893 s p b inst) (ec53842_526_1_10205 s p b inst)

private theorem ec53842_526_1_10254 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2865 (ec53842_526_1_8788 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2865 (ec53842_526_1_7266 s p) (ec53842_526_1_8788 s p b inst) (ec53842_526_1_10230 s p b inst)

private theorem ec53842_526_1_10288 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2719 (ec53842_526_1_8776 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2719 (ec53842_526_1_6497 s) (ec53842_526_1_8776 s p b inst) (ec53842_526_1_10254 s p b inst)

private theorem ec53842_526_1_10318 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2597 (ec53842_526_1_8741 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2597 (ec53842_526_1_7132 s b inst) (ec53842_526_1_8741 s p b inst) (ec53842_526_1_10288 s p b inst)

private theorem ec53842_526_1_10337 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2505 (ec53842_526_1_8709 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2505 (ec53842_526_1_6536 s) (ec53842_526_1_8709 s p b inst) (ec53842_526_1_10318 s p b inst)

private theorem ec53842_526_1_10363 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2292 (ec53842_526_1_8667 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2292 (ec53842_526_1_7353 s p) (ec53842_526_1_8667 s p b inst) (ec53842_526_1_10337 s p b inst)

private theorem ec53842_526_1_10394 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2248 (ec53842_526_1_8624 s p b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2248 (ec53842_526_1_7251 s b inst) (ec53842_526_1_8624 s p b inst) (ec53842_526_1_10363 s p b inst)

private theorem ec53842_526_1_10419 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_2009 (ec53842_526_1_8391 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_2009 (ec53842_526_1_7662 s p b inst) (ec53842_526_1_8391 s b inst) (ec53842_526_1_10394 s p b inst)

private theorem ec53842_526_1_10427 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s)) (Nat.add ec53842_526_1_5186 ec53842_526_1_5425) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10219 s p b inst (ec53842_526_1_9086 s p b inst ec53842_526_1_4154 (ec53842_526_1_6728 s) (ec53842_526_1_9059 s p b inst) (ec53842_526_1_9583 s p b inst))

private theorem ec53842_526_1_10437 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1939 (ec53842_526_1_8269 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1939 (ec53842_526_1_6600 s) (ec53842_526_1_8269 s b inst) (ec53842_526_1_10419 s p b inst)

private theorem ec53842_526_1_10458 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1780 (ec53842_526_1_8188 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1780 (ec53842_526_1_6822 s) (ec53842_526_1_8188 s b inst) (ec53842_526_1_10437 s p b inst)

private theorem ec53842_526_1_10468 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (ec53842_526_1_6726 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_4466 ec53842_526_1_1686) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9086 s p b inst ec53842_526_1_1686 (ec53842_526_1_6726 s) (ec53842_526_1_8092 s b inst) (ec53842_526_1_10458 s p b inst)

private theorem ec53842_526_1_10469 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1686 (ec53842_526_1_8092 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1686 (ec53842_526_1_6726 s) (ec53842_526_1_8092 s b inst) (ec53842_526_1_10458 s p b inst)

private theorem ec53842_526_1_10485 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1581 (ec53842_526_1_8005 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1581 (ec53842_526_1_6523 s) (ec53842_526_1_8005 s b inst) (ec53842_526_1_10469 s p b inst)

private theorem ec53842_526_1_10505 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1458 (ec53842_526_1_7931 s b inst) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1458 (ec53842_526_1_6687 s) (ec53842_526_1_7931 s b inst) (ec53842_526_1_10485 s p b inst)

private theorem ec53842_526_1_10534 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1280 (ec53842_526_1_7830 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1280 (ec53842_526_1_6519 b inst) (ec53842_526_1_7830 s) (ec53842_526_1_10505 s p b inst)

private theorem ec53842_526_1_10551 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_1175 (ec53842_526_1_7673 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_1175 (ec53842_526_1_6868 s) (ec53842_526_1_7673 s) (ec53842_526_1_10534 s p b inst)

private theorem ec53842_526_1_10560 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_934 (ec53842_526_1_7609 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_934 (ec53842_526_1_140 s) (ec53842_526_1_7609 s) (ec53842_526_1_10551 s p b inst)

private theorem ec53842_526_1_10577 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_671) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_671 ec53842_526_1_1638 (ec53842_526_1_7547 s) (ec53842_526_1_10560 s p b inst)

private theorem ec53842_526_1_10579 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_671 (ec53842_526_1_7547 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_671 ec53842_526_1_1638 (ec53842_526_1_7547 s) (ec53842_526_1_10560 s p b inst)

private theorem ec53842_526_1_10592 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_526_1_1638)) (Nat.mul (nat_lit 2) ec53842_526_1_4714) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9099 s p b inst (nat_lit 2) (ec53842_526_1_10577 s p b inst)

private theorem ec53842_526_1_10596 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_439 (ec53842_526_1_7186 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_439 (ec53842_526_1_6678 s) (ec53842_526_1_7186 s) (ec53842_526_1_10579 s p b inst)

private theorem ec53842_526_1_10607 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 ec53842_526_1_189) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst ec53842_526_1_189 ec53842_526_1_513 (ec53842_526_1_7016 s) (ec53842_526_1_10596 s p b inst)

private theorem ec53842_526_1_10608 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_189 (ec53842_526_1_7016 s) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_189 ec53842_526_1_513 (ec53842_526_1_7016 s) (ec53842_526_1_10596 s p b inst)

private theorem ec53842_526_1_10618 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1778) ec53842_526_1_4728 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_513 ec53842_526_1_1778)) (Nat.add ec53842_526_1_4597 ec53842_526_1_4728) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9088 s p b inst ec53842_526_1_513 ec53842_526_1_1778 ec53842_526_1_4597 ec53842_526_1_4728 (ec53842_526_1_10607 s p b inst)

private theorem ec53842_526_1_10621 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst) ec53842_526_1_143 ec53842_526_1_988 :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9082 s p b inst ec53842_526_1_143 (ec53842_526_1_6659 s) ec53842_526_1_988 (ec53842_526_1_10608 s p b inst)

private theorem ec53842_526_1_10634 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_4466 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9085 s p b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4401568460319631897754735851913885018459400)) (ec53842_526_1_10621 s p b inst)

private theorem ec53842_526_1_10641 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_526_1_335)) (Nat.mul (nat_lit 18446744073709551616) ec53842_526_1_4506) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9091 s p b inst ec53842_526_1_335 ec53842_526_1_4506 (nat_lit 18446744073709551616) (ec53842_526_1_10634 s p b inst)

private theorem ec53842_526_1_10651 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (ec53842_526_1_6726 s) ec53842_526_1_4854 → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4569 ec53842_526_1_4854) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_4569 ec53842_526_1_4854 (ec53842_526_1_10641 s p b inst)

private theorem ec53842_526_1_10694 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7172 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5337 ec53842_526_1_5979) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9095 s p b inst (ec53842_526_1_7172 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6885 b inst) (ec53842_526_1_6728 s)) ec53842_526_1_5337 ec53842_526_1_5979 (ec53842_526_1_9085 s p b inst ec53842_526_1_3700 (ec53842_526_1_7172 s b inst) (ec53842_526_1_9021 s p b inst) (ec53842_526_1_9724 s p b inst)) (ec53842_526_1_10427 s p b inst)

private theorem ec53842_526_1_10701 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5337 ec53842_526_1_5979) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_10694 s p b inst ((ec53842_526_1_7088 s b inst).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_526_1_7088 s b inst).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst) (Nat.add ec53842_526_1_1029 ec53842_526_1_1585) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6646 b inst) (nat_lit 0) (ec53842_526_1_350 ec53842_526_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7484 b inst)) (ec53842_526_1_7486 b inst ec53842_526_1_146 (ec53842_526_1_6646 b inst) (ec53842_526_1_6955 b inst) (ec53842_526_1_7487 b inst)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7484 b inst) ec53842_526_1_1029 ec53842_526_1_1585 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7484 b inst) ec53842_526_1_737 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7484 b inst) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6519 b inst) (nat_lit 0) ec53842_526_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7484 b inst)) (ec53842_526_1_7497 b inst (nat_lit 1) (ec53842_526_1_6519 b inst) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec53842_526_1_7995 b inst)) (ec53842_526_1_7604 b inst inst_1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7484 b inst) (ec53842_526_1_6718 b inst) (ec53842_526_1_6646 b inst) ec53842_526_1_744 ec53842_526_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7484 b inst) (ec53842_526_1_6519 b inst) ec53842_526_1_450 (nat_lit 200) (ec53842_526_1_7486 b inst (nat_lit 1) (ec53842_526_1_6519 b inst) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec53842_526_1_7995 b inst))) (ec53842_526_1_7497 b inst ec53842_526_1_146 (ec53842_526_1_6646 b inst) (ec53842_526_1_6955 b inst) (ec53842_526_1_7487 b inst)) (ec53842_526_1_7571 b inst)))) (ec53842_526_1_6628 s)))

private theorem ec53842_526_1_10709 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_526_1_6156) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6156 Bool.false (nat_lit 1638399) (ec53842_526_1_10701 s p b inst inst_1)

private theorem ec53842_526_1_10716 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6230 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6158 ec53842_526_1_6230) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_6158 ec53842_526_1_6230 Bool.false Bool.true (ec53842_526_1_10709 s p b inst inst_1)

private theorem ec53842_526_1_10848 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4569 ec53842_526_1_4854) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10651 s p b inst (ec53842_526_1_10468 s p b inst)

private theorem ec53842_526_1_10851 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_4569 ec53842_526_1_4854) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10848 s p b inst (ec53842_526_1_9434 s genericMarker)

private theorem ec53842_526_1_10852 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_513 ec53842_526_1_1778)) (Nat.add ec53842_526_1_4597 ec53842_526_1_4728) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10618 s p b inst (ec53842_526_1_10592 s p b inst)

private theorem ec53842_526_1_10856 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 59652376087777771519999)) ec53842_526_1_5676) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_5676 Bool.true (nat_lit 59652376087777771519999) (ec53842_526_1_10851 s genericMarker p b inst)

private theorem ec53842_526_1_10859 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_9084 s p b inst) ec53842_526_1_364 ec53842_526_1_5501 → @LT.lt Real Real.instLT ec53842_526_1_2438 ec53842_526_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5635 ec53842_526_1_5501) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9092 s p b inst ec53842_526_1_2438 ec53842_526_1_364 ec53842_526_1_5635 ec53842_526_1_5501 (ec53842_526_1_10852 s p b inst)

private theorem ec53842_526_1_10866 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) ec53842_526_1_6088 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5695 ec53842_526_1_6088) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9094 s p b inst ec53842_526_1_5695 ec53842_526_1_6088 Bool.true Bool.true (ec53842_526_1_10856 s genericMarker p b inst)

private theorem ec53842_526_1_10878 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_2438 ec53842_526_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5635 ec53842_526_1_5501) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10859 s p b inst (ec53842_526_1_9086 s p b inst ec53842_526_1_4383 ec53842_526_1_364 (ec53842_526_1_9080 s p b inst) (ec53842_526_1_9083 s p b inst))

private theorem ec53842_526_1_10879 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5635 ec53842_526_1_5501) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10878 s p b inst ec53842_526_1_6410

private theorem ec53842_526_1_10882 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec53842_526_1_6083) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9093 s p b inst ec53842_526_1_6083 Bool.true (nat_lit 107374182399) (ec53842_526_1_10879 s p b inst)

private theorem ec53842_526_1_11010 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_5695 ec53842_526_1_6088) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10866 s genericMarker p b inst (ec53842_526_1_10882 s p b inst)

private theorem ec53842_526_1_11018_s841_oai :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_9084 s p b inst) (Nat.add ec53842_526_1_6158 ec53842_526_1_6230) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_10716 s p b inst inst_1 (ec53842_526_1_11010 s genericMarker p b inst)

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11018_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11018_s841_oai
