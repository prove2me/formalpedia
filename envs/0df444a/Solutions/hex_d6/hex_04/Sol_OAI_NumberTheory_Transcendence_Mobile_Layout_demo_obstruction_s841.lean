-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:59:05.701468+00:00
-- url     : https://prove2.me/submissions/a9fa7deb-b84d-49cb-a607-83ce2948065d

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
import Definitions.hex_3c.hex_f0.Def_OAIQ841OZ015
import Definitions.hex_e2.hex_c5.Def_OAIQ841OZ022
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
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
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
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
import Theorems.hex_7f.hex_3b.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_M_quota_s841
import Theorems.hex_b3.hex_97.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Y_quota_s841
import Theorems.hex_5a.hex_75.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec12990_1786_1_1937_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841
import Theorems.hex_5b.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_sectors_quota_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (e : Env)

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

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

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -ₗ L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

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

section Natural
variable (m n : ℕ)

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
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

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)
theorem natNLt (a b : ℕ) (h : ¬a < b) : (b : ℝ) ≤ a := natLe b a (le_of_not_gt h)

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
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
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
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Grid_Vandermonde
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vandermonde transforms on finite grids

`vander n z`: rows indexed by samples `i : ι`, columns powers `0,...,n-1`. Entry
`z i ^ j` at `(i,j)`. The Lagrange matrix is inverse when there are exactly
`n` distinct samples. We bundle this change of basis in `vanderCoord`, and
estimate its norm. Logs in the estimates are natural.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix Polynomial
open MatrixApprox

variable {ι R K : Type*} {n : ℕ}

section Vander
variable [CommSemiring R] (z : ι → R)

theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl

theorem vander_mulVec_coeff {p : R[X]} (hp : p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i) := by
  ext i
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  simp only [mulVec, dotProduct, vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

end Vander

section Interp
variable [Field K] [Fintype ι] {z : ι → K}

theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!

theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc : Fintype.card ι ≤ n)
    (hz : Function.Injective z) :
    vander n z * lagrange n z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lagrange_apply, Matrix.one_apply]
  have hd : (Lagrange.basis univ z j).natDegree < n := by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j), card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)

end Interp

/-! ## Bounds

We first bound the Lagrange coefficients for an absolute value. The parameter
`c` in `v(x-y) ≤ c * max(v x, v y)` can be set to 2 in general or 1 if nonarchimedean.
-/

section Abv
variable [Field K] {v : AbsoluteValue K ℝ} {c : ℝ}
  (hsub : ∀ x y, v (x - y) ≤ c * max (v x) (v y))
include hsub

private theorem c_nonneg : 0 ≤ c := by
  have : 1 ≤ c := by simpa using hsub 1 0
  exact zero_le_one.trans this

private theorem bound_divisor_mul (x y : K) {p : K[X]} {M : ℝ}
    (hp : ∀ k, v (p.coeff k) ≤ M) (k : ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M := by
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    map_mul, map_inv₀, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM := (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM, one_mul, map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k

theorem abv_basis_coeff [DecidableEq ι] (s : Finset ι) (z : ι → K) (i : ι) (k : ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _

theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z : ι → K) (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _

open Real (exp)

theorem abv_lagrange_le_exp [Fintype ι] {z : ι → K} {C h b : ℝ}
    (hc : c ≤ exp C)
    (hh : 0 ≤ h) (hv : ∀ i, v (z i) ≤ exp h)
    (hs : ∀ i i', i ≠ i' → exp (-b) ≤ v (z i - z i'))
    (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1 : ℝ) * (C + h + b)) := by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard : (Fintype.card ι - 1 : ℝ) = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [hcard, Real.exp_nat_mul, ← prod_const]
  have c0 := c_nonneg hsub
  apply Finset.prod_le_prod
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb : (v (z i - z p))⁻¹ ≤ exp b := by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b, ← add_assoc, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)

end Abv

open Real (exp)

section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}

theorem Tame.injective (hz : Tame h z) : Function.Injective z := by
  intro i i' he
  by_contra hne
  have := (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this

variable [Fintype ι]

theorem Tame.small_lagrange (hz : Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z) := by
  have hsub : ∀ x y : K, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc : 2 ≤ exp 1 := (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v := NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]

end Norm

end OAI.NumberTheory.Transcendence.Grid
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Grid_Mv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multivariate Lagrange interpolation with coefficient bounds

For an affine box grid with finitely many nodes on each axis, take the
tensor product of the univariate basis. Here we package the basis elements
as polynomials; we take the number of nodes the same on each axis.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MvPolynomial

variable {B ι K : Type*} [Fintype B] [Fintype ι]

local notation "n" => Fintype.card ι

section
variable [Field K]

variable (z : B → ι → K) (i : B → ι)

theorem support_mvL {m : B →₀ ℕ} (hm : m ∈ (mvL z i).support) :
    ∃ e : B → Fin n, toExp e = m := by
  classical
  by_contra! h
  rw [mem_support_iff] at hm
  exact hm (by simp [mvL, coeff_sum, coeff_monomial, h])

theorem degreeOf_mvL (b : B) : degreeOf b (mvL z i) < n := by
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i b⟩
  apply lt_of_le_of_lt _ (Nat.pred_lt hn.ne')
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  exact Nat.le_pred_of_lt (e b).isLt

theorem eval_mvL (x : B → K) :
    eval x (mvL z i) =
      ∏ b, ∑ j : Fin n, x b ^ j.val * lagrange n (z b) j (i b) := by
  classical
  rw [mvL, map_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm,
    ← Finset.prod_mul_distrib]
  rfl

variable {z}

theorem eval_mvL_grid [DecidableEq (B → ι)] (hz : ∀ b, Function.Injective (z b))
    (j : B → ι) :
    eval (fun b => z b (j b)) (mvL z i) = if j = i then 1 else 0 := by
  classical
  rw [eval_mvL]
  have h (b : B) :
      (∑ k : Fin n, z b (j b) ^ k.val * lagrange n (z b) k (i b)) =
      if j b = i b then 1 else 0 := by
    change (vander n (z b) * lagrange n (z b)) (j b) (i b) = _
    rw [vander_mul_lagrange_of_le le_rfl (hz b), Matrix.one_apply]
  simp_rw [h]
  split
  · subst j; simp
  · rename_i hne
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

/-- Interpolation formula on a box grid. -/
theorem mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < n) :
    ∑ i : B → ι, C (eval (fun b => z b (i b)) p) * mvL z i = p := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun b => Finset.univ.image (z b))
  · intro b
    rw [Finset.card_image_of_injective _ (hz b), Finset.card_univ]
    apply (degreeOf_sub_le ..).trans_lt
    refine max_lt ?_ (hp b)
    apply (degreeOf_sum_le ..).trans_lt
    have hn := (Nat.zero_le _).trans_lt (hp b)
    rw [Finset.sup_lt_iff hn]
    intro i _
    apply (degreeOf_mul_le ..).trans_lt
    rw [degreeOf_C, zero_add]
    exact degreeOf_mvL ..
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    choose i hi using hx
    rw [← show (fun b => z b (i b)) = x from funext hi]
    simp [eval_mvL_grid _ hz]

theorem eval_mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < n) (x : B → K) :
    ∑ i : B → ι, eval (fun b => z b (i b)) p * eval x (mvL z i) = eval x p := by
  simpa only [map_sum, map_mul, eval_C] using congrArg (eval x) (mvL_interp hz hp)

end

open Real (exp)

end OAI.NumberTheory.Transcendence.Grid
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Samples
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resolving samples and plane covers

Interpolation criteria and stability rules. Also estimates for the
multivariate Lagrange basis, and affine-plane covering criteria.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix

namespace Grid
variable {B ι K : Type*} [Fintype B] [Fintype ι] [NormedField K]
  {z : B → ι → K} {x : B → K} {h t : ℝ}

theorem norm_eval_mvL (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t) (hx : ∀ b, ‖x b‖ ≤ exp t)
    (i : B → ι) :
    ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+2) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  rw [eval_mvL, norm_prod, Real.exp_nat_mul, ← Finset.card_univ (α := B),
    ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro b _
  let D := exp (((card ι - 1 : ℕ) : ℝ) * t) * exp (card ι * (2*h+1))
  refine (norm_sum_le _ _).trans ?_
  have hj (j : Fin (card ι)) : ‖x b‖ ^ j.val ≤ exp (((card ι - 1 : ℕ) : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx b) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp ht) (Nat.le_pred_of_lt j.isLt))
  refine (Finset.sum_le_card_nsmul _ _ D (fun j _ => ?term)).trans ?_
  case term =>
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hj j) ((hz b).small_lagrange j _) (norm_nonneg _) (Real.exp_nonneg _)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ D by unfold D; positivity)).trans ?_
  unfold D
  rw [← Real.exp_add, ← Real.exp_add]
  exact (congrArg exp (by ring)).le

theorem sum_norm_eval_mvL [DecidableEq B] (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    ∑ i : B → ι, ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+3) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => norm_eval_mvL hz ht hx i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact (congrArg exp (by ring)).le

end Grid

namespace Compiler.Samples

/-! ## Resolution calculus -/

variable {A B S T : Type}

section

variable {W : S → B → ℂ} {x : B → ℂ} {d : ℕ} {h h' : ℝ} [Fintype S] [Fintype T]

theorem Recovers.mono {d' : ℕ} (r : Recovers d h W x) (hd : d' ≤ d) (hh : h ≤ h') :
    Recovers d' h' W x := by
  obtain ⟨a, ha, he⟩ := r
  exact ⟨a, ha.trans (Real.exp_le_exp.mpr hh), fun p hp => he p (hp.trans hd)⟩

theorem Recovers.trans {V : T → B → ℂ}
    (r : Recovers d h W x) (s : ∀ i, Recovers d h' V (W i)) :
    Recovers d (h+h') V x := by
  obtain ⟨a, ha, he⟩ := r
  choose b hb hf using s
  refine ⟨fun j => ∑ i, a i * b i j, ?_, ?_⟩
  · rw [Real.exp_add]
    refine (Finset.sum_le_sum (fun j _ => norm_sum_le _ _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_nonneg h'))
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
  · intro p hp
    rw [he p hp]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hf i p hp]
    simp only [Finset.mul_sum, mul_assoc]

theorem Recovers.point (i : S) : Recovers d 0 W (W i) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · simp [apply_ite norm]
  · simp

variable [Fintype B]

theorem Resolves.recovers (r : Resolves d h W) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    Recovers d (h + card B * (d : ℝ) * t) W x :=
  r _ ht x hx

theorem Resolves.mono (r : Resolves d h W) (hh : h ≤ h') : Resolves d h' W :=
  fun _ ht _ hx => (r.recovers ht hx).mono le_rfl (by gcongr)

theorem Resolves.of_comp (f : T → S) (r : Resolves d h (W ∘ f)) : Resolves d h W := by
  intro t ht x hx
  exact ((r.recovers ht hx).trans (fun j => Recovers.point (f j))).mono le_rfl (by simp)

end

/-! ## Grids -/

open Grid

theorem resolves_grid [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι]
    {z : B → ι → ℂ} {h : ℝ} (hz : ∀ b, Tame h (z b)) {d : ℕ} (hd : d < card ι) :
    Resolves d (card B * (((d : ℝ)+1) * (2*h+3))) (fun i : B → ι => fun b => z b (i b)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Fin (d+1)) ≤ card ι by rw [Fintype.card_fin]; exact hd)
  let u (b) := z b ∘ e
  have hu (b) : Tame h (u b) :=
    ⟨(hz b).nonneg, fun i => (hz b).norm_le (e i),
      fun i j ne => (hz b).sep (e i) (e j) (e.injective.ne ne)⟩
  apply Resolves.of_comp (fun i : B → Fin (d+1) => e ∘ i)
  intro t ht x hx
  refine ⟨fun i => eval x (mvL u i), ?_, ?_⟩
  · have g := sum_norm_eval_mvL hu ht hx
    rw [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      mul_add (card B : ℝ), ← mul_assoc _ (d : ℝ)] at g
    exact g
  · intro p hp
    have deg (b : B) : degreeOf b p < card (Fin (d+1)) := by
      rw [Fintype.card_fin]
      exact ((degreeOf_le_totalDegree p b).trans hp).trans_lt (Nat.lt_succ_self d)
    rw [← eval_mvL_interp (fun b => (hu b).injective) deg x]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end Compiler.Samples

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))

theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)

end LowRank
end rank

section small

variable [NormedField K]

namespace MatSmall

theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i

end MatSmall
end small

section near

variable [NormedField K] [Fintype n]

namespace Near

@[symm]
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Polynomial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomiality after localization

This file handles two uses of low degree.

* In flat gauges, produce the expansion used for terminal behavior.
* For amplification of good behavior, show polynomial dependence
  of an entire sample-sliced recipe on the sample grid coordinates
  after labels have been made zero (at a fine localization). Here
  degree relative to row degree matters, for resampling with a
  prescribed number of samples.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction
open Compiler (Kernel Expands)
open MvPolynomial (totalDegree eval C)

variable {e : Layout}

/-! ## Flat block expansion -/

/-! ## Zero-label family and slicing by sample -/

/-! ## Resampling the clean slices -/

open MatrixApprox

namespace Lattice
variable {W : e.Points} {h : ℝ}

lemma bound (hw : Lattice h W) (i) : VecSmall h (W i) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact fun b => (hz b).norm_le _

lemma small_grid (hw : Lattice h W) :
    ∃ z : e.B → Fin e.edge → ℂ,
      (∀ b, Grid.Tame h (z b)) ∧ ∀ i, W (e.front i) = fun b => z b (i b) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨fun b => z b ∘ e.front1, fun b =>
    ⟨(hz b).nonneg, fun _ => (hz b).norm_le _,
      fun _ _ ne => (hz b).sep _ _ (e.front1.injective.ne ne)⟩, fun _ => rfl⟩

lemma solves (hw : Lattice h W) {d} (hd : d < e.edge) :
    Compiler.Samples.Resolves d (Fintype.card e.B * (((d:ℝ)+1) * (2*h+3))) (W ∘ e.front) := by
  obtain ⟨z, hz, he⟩ := hw.small_grid
  rw [Function.comp_def]
  simp_rw [he]
  exact Compiler.Samples.resolves_grid hz (by simpa)

end Lattice

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Rect
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum versus product monomial coordinates

Use row selections along the two embeddings to pass between joint and
rectangular degrees.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction.Rect

open Matrix
open scoped Kronecker

variable {I J K R : Type*}

section
variable [Semiring R]

lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]

lemma select_mul_apply [Fintype J] (f : I → J) (A : Matrix J K R) (i k) :
    (select R f * A) i k = A (f i) k := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_notMem [Fintype I] (A : Matrix K I R) (f : I → J) (k)
    {j} (hj : j ∉ Set.range f) :
    (A * select R f) k j = 0 := by
  classical
  simp [Matrix.mul_apply, select_apply, show ∀ i, f i ≠ j from fun i h => hj ⟨i,h⟩]

lemma select_prod {L : Type*} (f : I → J) (g : K → L) :
    select R (Prod.map f g) = select R f ⊗ₖ select R g := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [select_apply, ← ite_and, and_comm]

lemma select_id [DecidableEq I] :
    select R (id : I → I) = 1 := by
  ext
  simp [select_apply, Matrix.one_apply]

end

end OAI.NumberTheory.Transcendence.PolyAction.Rect
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.act_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.id_act
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

variable (R : Type) [CommRing R]

lemma entry_select : e.entry R = select R e.beginIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

lemma exit_select : e.exit R = select R e.endIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

variable {e R}

lemma formatted_sub (A B : e.FullMat R) :
    formatted (A-B) = formatted A - formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_sub, Matrix.sub_mul]
  rfl

variable {K : Type} {r a : ℝ}

lemma formatted_small [NormedField K] {A : e.FullMat K}
    (h : MatSmall a A) : MatSmall a (formatted A) := by
  suffices MatSmall a (rectified A) from this.transpose.submatrix _ _
  intro i j
  rw [rectified, entry_select, exit_select]
  by_cases hj : j ∈ Set.range e.beginIdx
  · obtain ⟨j, rfl⟩ := hj
    rw [mul_select_apply, select_mul_apply]
    exact h _ _
  · rw [mul_select_notMem _ _ _ hj]
    simpa using (Real.exp_pos a).le

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}

lemma CloseDown.surface (h : CloseDown G t r p A) :
    ∃ X : Gate e.ports K, G.toGame.lost t r X ∧ MatSmall (-p) (formatted A - X) := by
  obtain ⟨_,hc,ha⟩ := h
  exact ⟨_, hc, by rw [← formatted_sub]; exact formatted_small ha⟩

lemma CloseDown.obstruction {A : e.FullMat ℂ} {q}
    (h : CloseDown G 0 0 (e.setup.threshold q) A)
    (demo : e.setup.Demonstration (rectified A)ᵀ q) : False := by
  obtain ⟨_,hx,ha⟩ := h.surface
  exact G.good demo ha.near.symm hx

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_pos : 0 < e.quota := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))).1 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) h))))))) ((by decide +kernel))))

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
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)

private theorem ec99905_6761_1_103 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6761_1_10 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)

private theorem ec99905_6761_1_107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6761_1_10 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e)

private theorem ec99905_6761_1_109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_104 e) (ec99905_6761_1_104 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_6761_1_104 e)

private theorem ec99905_6761_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_6761_1_63 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 20) (ec99905_6761_1_27 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_6761_1_63 e) (ec99905_6761_1_27 e) Bool.false (nat_lit 20) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_6761_1_28 (ec99905_6761_1_27 e) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_6761_1_7))

private theorem ec99905_6761_1_131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) ec99905_6761_1_0 (ec99905_6761_1_40 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) ec99905_6761_1_0 (ec99905_6761_1_63 e) (ec99905_6761_1_40 e) (ec99905_6761_1_102 e)

private theorem ec99905_6761_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6761_1_44 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)

private theorem ec99905_6761_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6761_1_44 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)

private theorem ec99905_6761_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)

private theorem ec99905_6761_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) ec99905_6761_1_44 (ec99905_6761_1_140 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e)

private theorem ec99905_6761_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_6761_1_145 e)

private theorem ec99905_6761_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6761_1_145 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6761_1_145 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_6761_1_145 e)

private theorem ec99905_6761_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_6761_1_145 e)

private theorem ec99905_6761_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6761_1_145 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6761_1_145 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_6761_1_145 e)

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
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_148 e ec99905_6761_1_111 ec99905_6761_1_91 Bool.false Bool.true (ec99905_6761_1_146 e ec99905_6761_1_108 Bool.false (nat_lit 4) (ec99905_6761_1_149 e (ec99905_6761_1_104 e) (ec99905_6761_1_88 e) ec99905_6761_1_48 ec99905_6761_1_74 (ec99905_6761_1_141 e (nat_lit 1) (ec99905_6761_1_104 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360)) (ec99905_6761_1_158 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_6761_1_145 e) (ec99905_6761_1_81 e) ec99905_6761_1_69 (nat_lit 4) (ec99905_6761_1_142 e ec99905_6761_1_34 (ec99905_6761_1_81 e) (ec99905_6761_1_134 e) (ec99905_6761_1_153 e))) (ec99905_6761_1_19 e (ec99905_6761_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_6761_1_52 e)) (ec99905_6761_1_104 e) (ec99905_6761_1_88 e) (ec99905_6761_1_109 e) (ec99905_6761_1_24 e (nat_lit 4) (ec99905_6761_1_52 e) (ec99905_6761_1_81 e) (ec99905_6761_1_85 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_6761_1_87 e) (ec99905_6761_1_52 e) Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_6761_1_30 (ec99905_6761_1_52 e) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_6761_1_11))))))

private theorem ec99905_6761_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.mul (Nat.succ (nat_lit 4)) ec99905_6761_1_99) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_146 e ec99905_6761_1_99 Bool.false (nat_lit 4) (ec99905_6761_1_159 e)

private theorem ec99905_6761_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6761_1_81 e) (ec99905_6761_1_96 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_67 ec99905_6761_1_101) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6761_1_149 e (ec99905_6761_1_81 e) (ec99905_6761_1_96 e) ec99905_6761_1_67 ec99905_6761_1_101 (ec99905_6761_1_141 e ec99905_6761_1_34 (ec99905_6761_1_81 e) (ec99905_6761_1_134 e) (ec99905_6761_1_153 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_6761_1_145 e) (ec99905_6761_1_57 e) (ec99905_6761_1_57 e) ec99905_6761_1_60 ec99905_6761_1_60 (ec99905_6761_1_156 e) (ec99905_6761_1_156 e))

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
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6761_1_160 e (ec99905_6761_1_146 e ec99905_6761_1_86 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_6761_1_145 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6761_1_89 e) (nat_lit 0) ec99905_6761_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_6761_1_145 e)) (ec99905_6761_1_150 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_6761_1_16 e) (ec99905_6761_1_63 e)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec99905_6761_1_59 e)) (ec99905_6761_1_16 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_6761_1_59 e)).1 (ec99905_6761_1_6 e ec_h0).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 84) ec99905_6761_1_10 (ec99905_6761_1_94 e) (Nat.add ec99905_6761_1_37 ec99905_6761_1_49) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6761_1_63 e) (nat_lit 0) (ec99905_6761_1_15 ec99905_6761_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_6761_1_106 e)) (ec99905_6761_1_103 e ec99905_6761_1_0 (ec99905_6761_1_63 e) (ec99905_6761_1_40 e) (ec99905_6761_1_102 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_6761_1_106 e) ec99905_6761_1_37 ec99905_6761_1_49 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_6761_1_106 e) ec99905_6761_1_32 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_6761_1_106 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6761_1_27 e) (nat_lit 0) ec99905_6761_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_6761_1_106 e)) (ec99905_6761_1_107 e (nat_lit 1) (ec99905_6761_1_27 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec99905_6761_1_131 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6761_1_29 (ec99905_6761_1_27 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_6761_1_29 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_6761_1_29 ec99905_6761_1_14 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_6761_1_9))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_6761_1_9 (ec99905_6761_1_8 e) (ec99905_6761_1_6 e ec_h0).2.2.1).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_6761_1_106 e) (ec99905_6761_1_35 e) (ec99905_6761_1_63 e) ec99905_6761_1_33 ec99905_6761_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_6761_1_106 e) (ec99905_6761_1_27 e) ec99905_6761_1_22 (nat_lit 20) (ec99905_6761_1_103 e (nat_lit 1) (ec99905_6761_1_27 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec99905_6761_1_131 e))) (ec99905_6761_1_107 e ec99905_6761_1_0 (ec99905_6761_1_63 e) (ec99905_6761_1_40 e) (ec99905_6761_1_102 e)) (ec99905_6761_1_121 e)))))))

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
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6761_1_148 e ec99905_6761_1_122 ec99905_6761_1_126 Bool.false Bool.true (ec99905_6761_1_146 e ec99905_6761_1_118 Bool.false (nat_lit 1) (ec99905_6761_1_147 e (ec99905_6761_1_62 e) (ec99905_6761_1_89 e) ec99905_6761_1_64 ec99905_6761_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_6761_1_145 e) (ec99905_6761_1_57 e) ec99905_6761_1_61 (nat_lit 20) (ec99905_6761_1_141 e ec99905_6761_1_12 (ec99905_6761_1_57 e) (ec99905_6761_1_127 e) (ec99905_6761_1_155 e))) (ec99905_6761_1_150 e) (ec99905_6761_1_19 e (ec99905_6761_1_63 e) (ec99905_6761_1_35 e) (ec99905_6761_1_89 e) (ec99905_6761_1_62 e) (ec99905_6761_1_90 e) (ec99905_6761_1_24 e (nat_lit 20) (ec99905_6761_1_27 e) (ec99905_6761_1_57 e) (ec99905_6761_1_58 e)) (ec99905_6761_1_121 e)))) (ec99905_6761_1_166 e ec_h0)

private theorem ec99905_6761_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6761_1_145 e) (Nat.add ec99905_6761_1_128 ec99905_6761_1_133) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6761_1_169 e (ec99905_6761_1_170 e ec_h0)

private theorem ec99905_6761_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LT.lt Nat instLTNat (ec99905_6761_1_92 e) (ec99905_6761_1_68 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LT.lt Nat instLTNat (ec99905_6761_1_92 e) (ec99905_6761_1_68 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 360) ec99905_6761_1_44 (ec99905_6761_1_140 e) (Nat.add ec99905_6761_1_136 ec99905_6761_1_138) (ec99905_6761_1_148 e ec99905_6761_1_136 ec99905_6761_1_138 Bool.false Bool.true (ec99905_6761_1_148 e ec99905_6761_1_132 ec99905_6761_1_129 Bool.false Bool.false (ec99905_6761_1_165 e (ec99905_6761_1_146 e ec99905_6761_1_120 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_6761_1_145 e) (ec99905_6761_1_75 e) (ec99905_6761_1_95 e) ec99905_6761_1_72 ec99905_6761_1_77 (ec99905_6761_1_141 e ec99905_6761_1_36 (ec99905_6761_1_75 e) (ec99905_6761_1_135 e) (ec99905_6761_1_152 e)) (ec99905_6761_1_142 e ec99905_6761_1_41 (ec99905_6761_1_95 e) (ec99905_6761_1_137 e) (ec99905_6761_1_151 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt (ec99905_6761_1_92 e) (ec99905_6761_1_68 e) h)))) (ec99905_6761_1_167 e)) (ec99905_6761_1_171 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma degree_lt_edge : e.setup.degree < e.edge := by
  change 4 * (Fintype.card e.B + Fintype.card e.B) * e.k < _
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Nat instLTNat (ec99905_6761_1_92 e) (ec99905_6761_1_68 e)) (ec99905_6761_1_172 e ec_h0)))

omit [Big e] in
lemma edge_le_deg : e.edge ≤ e.deg := by rw [e.deg_eq]; omega

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}

section Demo

private theorem ec12990_1245_1_1 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec12990_1245_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1245_1_1 e ec_h0).2

private theorem ec12990_1245_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1245_1_6 e ec_h0).1

private theorem ec12990_1245_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_13 e)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e))) (@LE.le Real Real.instLE (ec12990_1245_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec12990_1245_1_13 e)

private theorem ec12990_1245_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1245_1_13 e) ec12990_1245_1_10)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1245_1_13 e) ec12990_1245_1_10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1245_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_13 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_13 e) → @LE.le Real Real.instLE (ec12990_1245_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1245_1_13 e) ec12990_1245_1_10) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_1245_1_13 e) ec12990_1245_1_10 ((by decide +kernel))).2

private theorem ec12990_1245_1_33 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_1245_1_32)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_1245_1_32)) ec12990_1245_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec12990_1245_1_32

private theorem ec12990_1245_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1245_1_39 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_1245_1_39 e))) (ec12990_1245_1_39 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec12990_1245_1_39 e)

private theorem ec12990_1245_1_42 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1245_1_39 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1245_1_40 e).1

private theorem ec12990_1245_1_48 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LT.lt Real Real.instLT (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LE.le Real Real.instLE (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LE.le Real Real.instLE (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LE.le Real Real.instLE (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_4 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_4 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)

private theorem ec12990_1245_1_74 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LT.lt Real Real.instLT (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LE.le Real Real.instLE (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LE.le Real Real.instLE (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LE.le Real Real.instLE (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_59 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_21 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_59 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_21 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)

private theorem ec12990_1245_1_91 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1245_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1245_1_41 e) (ec12990_1245_1_13 e) (ec12990_1245_1_42 e) (ec12990_1245_1_7 e ec_h0)

private theorem ec12990_1245_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1245_1_48 e).1 ((ec12990_1245_1_29 e).1 (ec12990_1245_1_91 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1245_1_14 (ec12990_1245_1_4 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec12990_1245_1_6 e ec_h0).2)

private theorem ec12990_1245_1_124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1245_1_74 e).1 (ec12990_1245_1_115 e ec_h0) ((ec12990_1245_1_20 e).2.1 (ec12990_1245_1_91 e ec_h0))

private theorem ec12990_1245_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1245_1_47 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)

private theorem ec12990_1245_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)

private theorem ec12990_1245_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1245_1_47 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)

private theorem ec12990_1245_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_47 (ec12990_1245_1_135 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)

private theorem ec12990_1245_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)) (ec12990_1245_1_18 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1245_1_47 ec12990_1245_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_138 e ec12990_1245_1_44 (ec12990_1245_1_18 e) (ec12990_1245_1_133 e) (ec12990_1245_1_141 e)

private theorem ec12990_1245_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_44 (ec12990_1245_1_133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_44 (ec12990_1245_1_18 e) (ec12990_1245_1_133 e) (ec12990_1245_1_141 e)

private theorem ec12990_1245_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_37 (ec12990_1245_1_132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_37 (ec12990_1245_1_9 e) (ec12990_1245_1_132 e) (ec12990_1245_1_151 e)

private theorem ec12990_1245_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_35 (ec12990_1245_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_35 (ec12990_1245_1_43 e) (ec12990_1245_1_131 e) (ec12990_1245_1_152 e)

private theorem ec12990_1245_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_31 (ec12990_1245_1_130 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_31 (ec12990_1245_1_19 e) (ec12990_1245_1_130 e) (ec12990_1245_1_153 e)

private theorem ec12990_1245_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_30 (ec12990_1245_1_128 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_30 (ec12990_1245_1_45 e) (ec12990_1245_1_128 e) (ec12990_1245_1_154 e)

private theorem ec12990_1245_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_28 (ec12990_1245_1_126 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_28 (ec12990_1245_1_23 e) (ec12990_1245_1_126 e) (ec12990_1245_1_155 e)

private theorem ec12990_1245_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_27 (ec12990_1245_1_122 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_27 (ec12990_1245_1_63 e) (ec12990_1245_1_122 e) (ec12990_1245_1_156 e)

private theorem ec12990_1245_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_25 (ec12990_1245_1_117 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_25 (ec12990_1245_1_85 e) (ec12990_1245_1_117 e) (ec12990_1245_1_157 e)

private theorem ec12990_1245_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_22 (ec12990_1245_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_22 (ec12990_1245_1_39 e) (ec12990_1245_1_109 e) (ec12990_1245_1_158 e)

private theorem ec12990_1245_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_15 ec12990_1245_1_92 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_15 (ec12990_1245_1_46 e) ec12990_1245_1_92 (ec12990_1245_1_159 e)

private theorem ec12990_1245_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_11 ec12990_1245_1_67 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_11 ec12990_1245_1_32 ec12990_1245_1_67 (ec12990_1245_1_160 e)

private theorem ec12990_1245_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_3 ec12990_1245_1_24 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_3 ec12990_1245_1_36 ec12990_1245_1_24 (ec12990_1245_1_161 e)

private theorem ec12990_1245_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)) ec12990_1245_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1245_1_47 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_138 e (nat_lit 1) ec12990_1245_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 243009847428)) (ec12990_1245_1_162 e)

private theorem ec12990_1245_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1245_1_85 e) (ec12990_1245_1_9 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_68 ec12990_1245_1_87) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_143 e (ec12990_1245_1_85 e) (ec12990_1245_1_9 e) ec12990_1245_1_68 ec12990_1245_1_87 (ec12990_1245_1_140 e ec12990_1245_1_25 (ec12990_1245_1_85 e) (ec12990_1245_1_117 e) (ec12990_1245_1_157 e)) (ec12990_1245_1_138 e ec12990_1245_1_37 (ec12990_1245_1_9 e) (ec12990_1245_1_132 e) (ec12990_1245_1_151 e))

private theorem ec12990_1245_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1245_1_45 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1245_1_19 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_81 ec12990_1245_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1245_1_19 e)) (ec12990_1245_1_45 e) ec12990_1245_1_81 ec12990_1245_1_75 (ec12990_1245_1_147 e (ec12990_1245_1_19 e) ec12990_1245_1_77 (nat_lit 1000) (ec12990_1245_1_140 e ec12990_1245_1_31 (ec12990_1245_1_19 e) (ec12990_1245_1_130 e) (ec12990_1245_1_153 e))) (ec12990_1245_1_138 e ec12990_1245_1_30 (ec12990_1245_1_45 e) (ec12990_1245_1_128 e) (ec12990_1245_1_154 e))

private theorem ec12990_1245_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_81 ec12990_1245_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_165 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_1245_1_12 e) ec12990_1245_1_8 ((by decide +kernel))).2.2.1

private theorem ec12990_1245_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1245_1_46 e) (ec12990_1245_1_18 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_62 ec12990_1245_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_148 e (ec12990_1245_1_46 e) (ec12990_1245_1_18 e) ec12990_1245_1_62 ec12990_1245_1_88 (ec12990_1245_1_140 e ec12990_1245_1_15 (ec12990_1245_1_46 e) ec12990_1245_1_92 (ec12990_1245_1_159 e)) (ec12990_1245_1_150 e)

private theorem ec12990_1245_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1245_1_14)) (Nat.mul (nat_lit 100) ec12990_1245_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_147 e ec12990_1245_1_14 ec12990_1245_1_52 (nat_lit 100) (ec12990_1245_1_140 e (nat_lit 1) ec12990_1245_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 243009847428)) (ec12990_1245_1_162 e))

private theorem ec12990_1245_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1245_1_14) (Nat.mul (nat_lit 1048576) ec12990_1245_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_1245_1_137 e) ec12990_1245_1_14 ec12990_1245_1_51 (nat_lit 1048576) (ec12990_1245_1_163 e)

private theorem ec12990_1245_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_62 ec12990_1245_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_167 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_1245_1_41 e) (ec12990_1245_1_13 e) (ec12990_1245_1_7 e ec_h0) (ec12990_1245_1_42 e))

private theorem ec12990_1245_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 589823)) ec12990_1245_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_106 Bool.false (nat_lit 589823) (ec12990_1245_1_166 e)

private theorem ec12990_1245_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1245_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add (nat_lit 0) ec12990_1245_1_51) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_143 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1245_1_14 (nat_lit 0) ec12990_1245_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_1245_1_137 e)) (ec12990_1245_1_163 e)

private theorem ec12990_1245_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add (nat_lit 0) ec12990_1245_1_51) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_172 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec12990_1245_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) ec12990_1245_1_32 ec12990_1245_1_58 → @Eq Real ec12990_1245_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1245_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_55 ec12990_1245_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1245_1_14) ec12990_1245_1_32 ec12990_1245_1_55 ec12990_1245_1_58 (ec12990_1245_1_168 e)

private theorem ec12990_1245_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 8)) ec12990_1245_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_142 e ec12990_1245_1_103 Bool.false (nat_lit 8) (ec12990_1245_1_170 e ec_h0)

private theorem ec12990_1245_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 58972962815)) ec12990_1245_1_57) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_57 Bool.true (nat_lit 58972962815) (ec12990_1245_1_173 e)

private theorem ec12990_1245_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_114 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_105 ec12990_1245_1_114) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_105 ec12990_1245_1_114 Bool.false Bool.true (ec12990_1245_1_175 e ec_h0)

private theorem ec12990_1245_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_96 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_61 ec12990_1245_1_96) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_144 e ec12990_1245_1_61 ec12990_1245_1_96 Bool.true Bool.false (ec12990_1245_1_176 e)

private theorem ec12990_1245_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_63 e) (ec12990_1245_1_23 e))) (Nat.add ec12990_1245_1_70 ec12990_1245_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_146 e (ec12990_1245_1_63 e) (ec12990_1245_1_23 e) ec12990_1245_1_70 ec12990_1245_1_72 (ec12990_1245_1_140 e ec12990_1245_1_27 (ec12990_1245_1_63 e) (ec12990_1245_1_122 e) (ec12990_1245_1_156 e)) (ec12990_1245_1_140 e ec12990_1245_1_28 (ec12990_1245_1_23 e) (ec12990_1245_1_126 e) (ec12990_1245_1_155 e))

private theorem ec12990_1245_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1245_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_43 e) (ec12990_1245_1_9 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_110 ec12990_1245_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_43 e) (ec12990_1245_1_9 e)) (ec12990_1245_1_63 e) ec12990_1245_1_110 ec12990_1245_1_71 (ec12990_1245_1_146 e (ec12990_1245_1_43 e) (ec12990_1245_1_9 e) ec12990_1245_1_83 ec12990_1245_1_86 (ec12990_1245_1_140 e ec12990_1245_1_35 (ec12990_1245_1_43 e) (ec12990_1245_1_131 e) (ec12990_1245_1_152 e)) (ec12990_1245_1_140 e ec12990_1245_1_37 (ec12990_1245_1_9 e) (ec12990_1245_1_132 e) (ec12990_1245_1_151 e))) (ec12990_1245_1_138 e ec12990_1245_1_27 (ec12990_1245_1_63 e) (ec12990_1245_1_122 e) (ec12990_1245_1_156 e))

private theorem ec12990_1245_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (ec12990_1245_1_85 e) ec12990_1245_1_69 → @Eq Real (ec12990_1245_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_63 e) (ec12990_1245_1_23 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_102 ec12990_1245_1_69) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_63 e) (ec12990_1245_1_23 e)) (ec12990_1245_1_85 e) ec12990_1245_1_102 ec12990_1245_1_69 (ec12990_1245_1_179 e)

private theorem ec12990_1245_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_110 ec12990_1245_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_180 e ((ec12990_1245_1_48 e).2.2.2.2.2.2.2.2.2.2.1 (ec12990_1245_1_115 e ec_h0))

private theorem ec12990_1245_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1245_1_36 (ec12990_1245_1_19 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_53 ec12990_1245_1_78) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_148 e ec12990_1245_1_36 (ec12990_1245_1_19 e) ec12990_1245_1_53 ec12990_1245_1_78 (ec12990_1245_1_140 e ec12990_1245_1_3 ec12990_1245_1_36 ec12990_1245_1_24 (ec12990_1245_1_161 e)) (ec12990_1245_1_138 e ec12990_1245_1_31 (ec12990_1245_1_19 e) (ec12990_1245_1_130 e) (ec12990_1245_1_153 e))

private theorem ec12990_1245_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_53 ec12990_1245_1_78) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_183 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_1245_1_34 (ec12990_1245_1_12 e) (ec12990_1245_1_1 e ec_h0).1 ec12990_1245_1_33.1)

private theorem ec12990_1245_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_116 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_118 ec12990_1245_1_116) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_118 ec12990_1245_1_116 Bool.false Bool.false (ec12990_1245_1_182 e ec_h0)

private theorem ec12990_1245_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 589823999)) ec12990_1245_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_142 e ec12990_1245_1_100 Bool.false (nat_lit 589823999) (ec12990_1245_1_184 e ec_h0)

private theorem ec12990_1245_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1245_1_46 e) (ec12990_1245_1_39 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_66 ec12990_1245_1_64) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (ec12990_1245_1_39 e) (ec12990_1245_1_46 e) ec12990_1245_1_66 ec12990_1245_1_64 (ec12990_1245_1_140 e ec12990_1245_1_22 (ec12990_1245_1_39 e) (ec12990_1245_1_109 e) (ec12990_1245_1_158 e)) (ec12990_1245_1_138 e ec12990_1245_1_15 (ec12990_1245_1_46 e) ec12990_1245_1_92 (ec12990_1245_1_159 e))

private theorem ec12990_1245_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_66 ec12990_1245_1_64) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_187 e (ec12990_1245_1_40 e).2

private theorem ec12990_1245_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 8)) ec12990_1245_1_98) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_98 Bool.false (nat_lit 8) (ec12990_1245_1_188 e)

private theorem ec12990_1245_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_99 ec12990_1245_1_119) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_144 e ec12990_1245_1_99 ec12990_1245_1_119 Bool.false Bool.false (ec12990_1245_1_189 e)

private theorem ec12990_1245_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_39 e) ec12990_1245_1_17) (Nat.add ec12990_1245_1_65 ec12990_1245_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_1245_1_137 e) (ec12990_1245_1_39 e) ec12990_1245_1_17 ec12990_1245_1_65 ec12990_1245_1_56 (ec12990_1245_1_138 e ec12990_1245_1_22 (ec12990_1245_1_39 e) (ec12990_1245_1_109 e) (ec12990_1245_1_158 e)) (ec12990_1245_1_169 e)

private theorem ec12990_1245_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1245_1_36 ec12990_1245_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_60 ec12990_1245_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e ec12990_1245_1_32 ec12990_1245_1_36 ec12990_1245_1_60 ec12990_1245_1_54 (ec12990_1245_1_140 e ec12990_1245_1_11 ec12990_1245_1_32 ec12990_1245_1_67 (ec12990_1245_1_160 e)) (ec12990_1245_1_138 e ec12990_1245_1_3 ec12990_1245_1_36 ec12990_1245_1_24 (ec12990_1245_1_161 e))

private theorem ec12990_1245_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_60 ec12990_1245_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_192 e ec12990_1245_1_33.2

private theorem ec12990_1245_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 589823999)) ec12990_1245_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_94 Bool.false (nat_lit 589823999) (ec12990_1245_1_193 e)

private theorem ec12990_1245_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1245_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1245_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_55 ec12990_1245_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_174 e (ec12990_1245_1_138 e ec12990_1245_1_11 ec12990_1245_1_32 ec12990_1245_1_67 (ec12990_1245_1_160 e))

private theorem ec12990_1245_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_55 ec12990_1245_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_195 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec12990_1245_1_32 ec12990_1245_1_14 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))

private theorem ec12990_1245_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 589823999)) ec12990_1245_1_93) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_93 Bool.false (nat_lit 589823999) (ec12990_1245_1_196 e)

private theorem ec12990_1245_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1245_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_63 e) (ec12990_1245_1_23 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_102 ec12990_1245_1_69) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_181 e (ec12990_1245_1_138 e ec12990_1245_1_25 (ec12990_1245_1_85 e) (ec12990_1245_1_117 e) (ec12990_1245_1_157 e))

private theorem ec12990_1245_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_102 ec12990_1245_1_69) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_198 e ((ec12990_1245_1_74 e).2.2.2.2.2.2.2.2.2.2.1 (ec12990_1245_1_124 e ec_h0))

private theorem ec12990_1245_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_95 ec12990_1245_1_108) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_144 e ec12990_1245_1_95 ec12990_1245_1_108 Bool.false Bool.false (ec12990_1245_1_197 e)

private theorem ec12990_1245_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_112 ec12990_1245_1_101) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_112 ec12990_1245_1_101 Bool.false Bool.false (ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1245_1_18 e)) (ec12990_1245_1_43 e) ec12990_1245_1_90 ec12990_1245_1_84 (ec12990_1245_1_147 e (ec12990_1245_1_18 e) ec12990_1245_1_89 (nat_lit 10) (ec12990_1245_1_140 e ec12990_1245_1_44 (ec12990_1245_1_18 e) (ec12990_1245_1_133 e) (ec12990_1245_1_141 e))) (ec12990_1245_1_138 e ec12990_1245_1_35 (ec12990_1245_1_43 e) (ec12990_1245_1_131 e) (ec12990_1245_1_152 e)) (ec12990_1245_1_29 e).2.1) (ec12990_1245_1_186 e ec_h0)

private theorem ec12990_1245_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1245_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_39 e) ec12990_1245_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_79 ec12990_1245_1_97) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_143 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1245_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_39 e) ec12990_1245_1_17) ec12990_1245_1_79 ec12990_1245_1_97 (ec12990_1245_1_147 e (ec12990_1245_1_45 e) ec12990_1245_1_76 (nat_lit 65536) (ec12990_1245_1_140 e ec12990_1245_1_30 (ec12990_1245_1_45 e) (ec12990_1245_1_128 e) (ec12990_1245_1_154 e))) (ec12990_1245_1_191 e)

private theorem ec12990_1245_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_79 ec12990_1245_1_97) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_202 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec12990_1245_1_39 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec12990_1245_1_12 e) ec12990_1245_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec12990_1245_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 8)) ec12990_1245_1_113) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_113 Bool.true (nat_lit 8) (ec12990_1245_1_203 e)

private theorem ec12990_1245_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_107 ec12990_1245_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_107 ec12990_1245_1_120 Bool.false Bool.false (ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1245_1_18 e)) (ec12990_1245_1_23 e) ec12990_1245_1_88 ec12990_1245_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec12990_1245_1_137 e) (ec12990_1245_1_18 e) ec12990_1245_1_88 (ec12990_1245_1_150 e)) (ec12990_1245_1_138 e ec12990_1245_1_28 (ec12990_1245_1_23 e) (ec12990_1245_1_126 e) (ec12990_1245_1_155 e)) (ec12990_1245_1_20 e).1) (ec12990_1245_1_201 e ec_h0)

private theorem ec12990_1245_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_61 ec12990_1245_1_96) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_178 e (ec12990_1245_1_194 e)

private theorem ec12990_1245_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_136 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_129 ec12990_1245_1_136) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_129 ec12990_1245_1_136 Bool.false Bool.true (ec12990_1245_1_205 e ec_h0)

private theorem ec12990_1245_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_95 ec12990_1245_1_108) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_200 e (ec12990_1245_1_171 e)

private theorem ec12990_1245_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_118 ec12990_1245_1_116) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_185 e ec_h0 (ec12990_1245_1_199 e ec_h0)

private theorem ec12990_1245_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_105 ec12990_1245_1_114) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_177 e ec_h0 (ec12990_1245_1_204 e)

private theorem ec12990_1245_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_123 ec12990_1245_1_127) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_123 ec12990_1245_1_127 Bool.true Bool.false (ec12990_1245_1_210 e ec_h0)

private theorem ec12990_1245_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_99 ec12990_1245_1_119) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_190 e (ec12990_1245_1_208 e)

private theorem ec12990_1245_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_123 ec12990_1245_1_127) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_211 e ec_h0 (ec12990_1245_1_209 e ec_h0)

private theorem ec12990_1245_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_129 ec12990_1245_1_136) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_207 e ec_h0 (ec12990_1245_1_213 e ec_h0)

private theorem ec12990_1245_1_215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1245_1_4 e) (ec12990_1245_1_80 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1245_1_4 e) (ec12990_1245_1_80 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) (Nat.add ec12990_1245_1_134 ec12990_1245_1_149) (ec12990_1245_1_144 e ec12990_1245_1_134 ec12990_1245_1_149 Bool.true Bool.true (ec12990_1245_1_144 e ec12990_1245_1_121 ec12990_1245_1_125 Bool.true Bool.false (ec12990_1245_1_144 e ec12990_1245_1_104 ec12990_1245_1_111 Bool.true Bool.true (ec12990_1245_1_164 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec12990_1245_1_82 e) (ec12990_1245_1_4 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec12990_1245_1_4 e) (ec12990_1245_1_80 e) h) (ec12990_1245_1_124 e ec_h0))) (ec12990_1245_1_206 e)) (ec12990_1245_1_212 e)) (ec12990_1245_1_214 e ec_h0)) ((by decide +kernel))

private theorem ec12990_1337_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec12990_1337_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_8 e ec_h0).2

private theorem ec12990_1337_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_10 e ec_h0).1

private theorem ec12990_1337_1_16 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_10 e ec_h0).2

private theorem ec12990_1337_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_16 e ec_h0).1

private theorem ec12990_1337_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_16 e ec_h0).2

private theorem ec12990_1337_1_34 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_27 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec12990_1337_1_27 e)

private theorem ec12990_1337_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_1337_1_27 e)

private theorem ec12990_1337_1_61 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1337_1_27 e) ec12990_1337_1_20)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1337_1_27 e) ec12990_1337_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1337_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1337_1_27 e) ec12990_1337_1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_1337_1_27 e) ec12990_1337_1_20 ((by decide +kernel))).2

private theorem ec12990_1337_1_62 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_9 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_32 (ec12990_1337_1_9 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec12990_1337_1_17 e ec_h0)

private theorem ec12990_1337_1_69 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_1337_1_67)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_1337_1_67)) ec12990_1337_1_67) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec12990_1337_1_67

private theorem ec12990_1337_1_74 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_70 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_70 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec12990_1337_1_70 e)

private theorem ec12990_1337_1_82 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1337_1_79 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_1337_1_79 e))) (ec12990_1337_1_79 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec12990_1337_1_79 e)

private theorem ec12990_1337_1_83 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1337_1_79 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1337_1_82 e).1

private theorem ec12990_1337_1_88 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec12990_1337_1_40 (ec12990_1337_1_42 e)) (ec12990_1337_1_42 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec12990_1337_1_40 (ec12990_1337_1_42 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec12990_1337_1_19)

private theorem ec12990_1337_1_92 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LT.lt Real Real.instLT (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_9 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_9 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)

private theorem ec12990_1337_1_94 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_9 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_9 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1337_1_92 e).2.2.2.2

private theorem ec12990_1337_1_96 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LE.le Real Real.instLE (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_77 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_77 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_39 e (ec12990_1337_1_77 e)

private theorem ec12990_1337_1_120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_23 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)

private theorem ec12990_1337_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_23 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)

private theorem ec12990_1337_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) ec12990_1337_1_23 (ec12990_1337_1_111 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)

private theorem ec12990_1337_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_27 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_80 e) (ec12990_1337_1_27 e) (ec12990_1337_1_83 e) (ec12990_1337_1_14 e ec_h0)

private theorem ec12990_1337_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_42 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_45 (ec12990_1337_1_42 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_1337_1_45 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec12990_1337_1_45 ec12990_1337_1_32 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec12990_1337_1_26))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec12990_1337_1_26 (ec12990_1337_1_24 e) (ec12990_1337_1_18 e ec_h0).1).1

private theorem ec12990_1337_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_92 e).1 ((ec12990_1337_1_61 e).1 (ec12990_1337_1_146 e ec_h0)) (ec12990_1337_1_62 e ec_h0)

private theorem ec12990_1337_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) ec12990_1337_1_3 (ec12990_1337_1_57 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) ec12990_1337_1_3 (ec12990_1337_1_77 e) (ec12990_1337_1_57 e) (ec12990_1337_1_123 e)

private theorem ec12990_1337_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_117 (ec12990_1337_1_278 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_41 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_286 e (ec12990_1337_1_41 e)

private theorem ec12990_1337_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_32 ec12990_1337_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1337_1_32) (Nat.mul n ec12990_1337_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_294 e ec12990_1337_1_32 ec12990_1337_1_125

private theorem ec12990_1337_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_115 (ec12990_1337_1_277 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_115 (ec12990_1337_1_105 e) (ec12990_1337_1_277 e) (ec12990_1337_1_282 e)

private theorem ec12990_1337_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_112 (ec12990_1337_1_276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_112 (ec12990_1337_1_46 e) (ec12990_1337_1_276 e) (ec12990_1337_1_300 e)

private theorem ec12990_1337_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_46 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_112 (ec12990_1337_1_46 e) (ec12990_1337_1_276 e) (ec12990_1337_1_300 e)

private theorem ec12990_1337_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_110 (ec12990_1337_1_274 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_110 (ec12990_1337_1_85 e) (ec12990_1337_1_274 e) (ec12990_1337_1_301 e)

private theorem ec12990_1337_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_109 (ec12990_1337_1_273 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_109 (ec12990_1337_1_98 e) (ec12990_1337_1_273 e) (ec12990_1337_1_303 e)

private theorem ec12990_1337_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_105 e) ec12990_1337_1_187 → @Eq Real (ec12990_1337_1_98 e) (ec12990_1337_1_105 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_178 ec12990_1337_1_187) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_98 e) (ec12990_1337_1_105 e) ec12990_1337_1_178 ec12990_1337_1_187 (ec12990_1337_1_284 e ec12990_1337_1_109 (ec12990_1337_1_98 e) (ec12990_1337_1_273 e) (ec12990_1337_1_303 e))

private theorem ec12990_1337_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_41 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_107 (ec12990_1337_1_41 e) (ec12990_1337_1_272 e) (ec12990_1337_1_304 e)

private theorem ec12990_1337_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_107 (ec12990_1337_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_107 (ec12990_1337_1_41 e) (ec12990_1337_1_272 e) (ec12990_1337_1_304 e)

private theorem ec12990_1337_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_107 (ec12990_1337_1_41 e) (ec12990_1337_1_272 e) (ec12990_1337_1_304 e)

private theorem ec12990_1337_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1337_1_41 e))) (Nat.mul (nat_lit 10) ec12990_1337_1_176) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_288 e (ec12990_1337_1_41 e) ec12990_1337_1_176 (nat_lit 10) (ec12990_1337_1_306 e)

private theorem ec12990_1337_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_84 e) ec12990_1337_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) (ec12990_1337_1_84 e)) (Nat.add ec12990_1337_1_175 ec12990_1337_1_142) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_295 e (ec12990_1337_1_84 e) ec12990_1337_1_175 ec12990_1337_1_142 (ec12990_1337_1_308 e)

private theorem ec12990_1337_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_98 e) ec12990_1337_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) (ec12990_1337_1_98 e)) (Nat.add ec12990_1337_1_175 ec12990_1337_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_295 e (ec12990_1337_1_98 e) ec12990_1337_1_175 ec12990_1337_1_180 (ec12990_1337_1_308 e)

private theorem ec12990_1337_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_114 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_104 (ec12990_1337_1_114 e) (ec12990_1337_1_268 e) (ec12990_1337_1_307 e)

private theorem ec12990_1337_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_104 (ec12990_1337_1_268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_104 (ec12990_1337_1_114 e) (ec12990_1337_1_268 e) (ec12990_1337_1_307 e)

private theorem ec12990_1337_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_104 (ec12990_1337_1_114 e) (ec12990_1337_1_268 e) (ec12990_1337_1_307 e)

private theorem ec12990_1337_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_86 e) ec12990_1337_1_169 → @Eq Real (ec12990_1337_1_86 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1337_1_41 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_179 ec12990_1337_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1337_1_41 e)) (ec12990_1337_1_86 e) ec12990_1337_1_179 ec12990_1337_1_169 (ec12990_1337_1_309 e)

private theorem ec12990_1337_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_98 e) (ec12990_1337_1_105 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_178 ec12990_1337_1_187) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_305 e (ec12990_1337_1_283 e ec12990_1337_1_115 (ec12990_1337_1_105 e) (ec12990_1337_1_277 e) (ec12990_1337_1_282 e))

private theorem ec12990_1337_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_178 ec12990_1337_1_187) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_316 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec12990_1337_1_95 e) (ec12990_1337_1_102 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec12990_1337_1_63 e) (ec12990_1337_1_0 e)))

private theorem ec12990_1337_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_48 e (ec12990_1337_1_98 e)) ec12990_1337_1_228 → @Eq Real (ec12990_1337_1_114 e) (ec12990_1337_1_48 e (ec12990_1337_1_98 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_173 ec12990_1337_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_114 e) (ec12990_1337_1_48 e (ec12990_1337_1_98 e)) ec12990_1337_1_173 ec12990_1337_1_228 (ec12990_1337_1_312 e)

private theorem ec12990_1337_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_101 (ec12990_1337_1_267 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_101 (ec12990_1337_1_21 e) (ec12990_1337_1_267 e) (ec12990_1337_1_313 e)

private theorem ec12990_1337_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_21 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_101 (ec12990_1337_1_21 e) (ec12990_1337_1_267 e) (ec12990_1337_1_313 e)

private theorem ec12990_1337_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_21 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_101 (ec12990_1337_1_21 e) (ec12990_1337_1_267 e) (ec12990_1337_1_313 e)

private theorem ec12990_1337_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1337_1_46 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_186 ec12990_1337_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1337_1_46 e)) (ec12990_1337_1_85 e) ec12990_1337_1_186 ec12990_1337_1_182 (ec12990_1337_1_288 e (ec12990_1337_1_46 e) ec12990_1337_1_183 (nat_lit 1000) (ec12990_1337_1_284 e ec12990_1337_1_112 (ec12990_1337_1_46 e) (ec12990_1337_1_276 e) (ec12990_1337_1_300 e))) (ec12990_1337_1_283 e ec12990_1337_1_110 (ec12990_1337_1_85 e) (ec12990_1337_1_274 e) (ec12990_1337_1_301 e))

private theorem ec12990_1337_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_186 ec12990_1337_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_322 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_1337_1_30 e) ec12990_1337_1_22 ((by decide +kernel))).2.2.1

private theorem ec12990_1337_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_229) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_229 Bool.false (nat_lit 12799) (ec12990_1337_1_317 e)

private theorem ec12990_1337_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_86 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_97 (ec12990_1337_1_86 e) (ec12990_1337_1_265 e) (ec12990_1337_1_319 e)

private theorem ec12990_1337_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_97 (ec12990_1337_1_265 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_97 (ec12990_1337_1_86 e) (ec12990_1337_1_265 e) (ec12990_1337_1_319 e)

private theorem ec12990_1337_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_86 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_97 (ec12990_1337_1_86 e) (ec12990_1337_1_265 e) (ec12990_1337_1_319 e)

private theorem ec12990_1337_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 6710886399)) ec12990_1337_1_231) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_231 Bool.false (nat_lit 6710886399) (ec12990_1337_1_323 e)

private theorem ec12990_1337_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_256 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_232 ec12990_1337_1_256) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_232 ec12990_1337_1_256 Bool.false Bool.false (ec12990_1337_1_324 e)

private theorem ec12990_1337_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_21 e)) ec12990_1337_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e))) (Nat.add ec12990_1337_1_170 ec12990_1337_1_171) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_1337_1_281 e) (ec12990_1337_1_86 e) (ec12990_1337_1_21 e) ec12990_1337_1_170 ec12990_1337_1_171 (ec12990_1337_1_325 e)

private theorem ec12990_1337_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_234 ec12990_1337_1_227) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_234 ec12990_1337_1_227 Bool.false Bool.false (ec12990_1337_1_328 e)

private theorem ec12990_1337_1_332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_93 (ec12990_1337_1_103 e) (ec12990_1337_1_262 e) (ec12990_1337_1_326 e)

private theorem ec12990_1337_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_93 (ec12990_1337_1_262 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_93 (ec12990_1337_1_103 e) (ec12990_1337_1_262 e) (ec12990_1337_1_326 e)

private theorem ec12990_1337_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_103 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_93 (ec12990_1337_1_103 e) (ec12990_1337_1_262 e) (ec12990_1337_1_326 e)

private theorem ec12990_1337_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_114 e) ec12990_1337_1_174 → @LT.lt Real Real.instLT (ec12990_1337_1_103 e) (ec12990_1337_1_114 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_166 ec12990_1337_1_174) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_290 e (ec12990_1337_1_103 e) (ec12990_1337_1_114 e) ec12990_1337_1_166 ec12990_1337_1_174 (ec12990_1337_1_334 e)

private theorem ec12990_1337_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_91) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_91 ec12990_1337_1_11 (ec12990_1337_1_259 e) (ec12990_1337_1_333 e)

private theorem ec12990_1337_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_91) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_91 ec12990_1337_1_11 (ec12990_1337_1_259 e) (ec12990_1337_1_333 e)

private theorem ec12990_1337_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_91 (ec12990_1337_1_259 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_91 ec12990_1337_1_11 (ec12990_1337_1_259 e) (ec12990_1337_1_333 e)

private theorem ec12990_1337_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) (Nat.mul (nat_lit 2) ec12990_1337_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_294 e ec12990_1337_1_11 ec12990_1337_1_163 (nat_lit 2) (ec12990_1337_1_337 e)

private theorem ec12990_1337_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11)) (Nat.mul (nat_lit 256) ec12990_1337_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_288 e ec12990_1337_1_11 ec12990_1337_1_164 (nat_lit 256) (ec12990_1337_1_336 e)

private theorem ec12990_1337_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_79 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_87 (ec12990_1337_1_79 e) (ec12990_1337_1_254 e) (ec12990_1337_1_338 e)

private theorem ec12990_1337_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_79 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_87 (ec12990_1337_1_79 e) (ec12990_1337_1_254 e) (ec12990_1337_1_338 e)

private theorem ec12990_1337_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_87 (ec12990_1337_1_254 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_87 (ec12990_1337_1_79 e) (ec12990_1337_1_254 e) (ec12990_1337_1_338 e)

private theorem ec12990_1337_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) (ec12990_1337_1_98 e)) (Nat.add ec12990_1337_1_175 ec12990_1337_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_311 e (ec12990_1337_1_283 e ec12990_1337_1_109 (ec12990_1337_1_98 e) (ec12990_1337_1_273 e) (ec12990_1337_1_303 e))

private theorem ec12990_1337_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) ec12990_1337_1_139 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_168 ec12990_1337_1_139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) ec12990_1337_1_168 ec12990_1337_1_139 (ec12990_1337_1_340 e)

private theorem ec12990_1337_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_43 ec12990_1337_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_79 e) ec12990_1337_1_43) (Nat.add ec12990_1337_1_162 ec12990_1337_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_286 e (ec12990_1337_1_79 e) ec12990_1337_1_43 ec12990_1337_1_162 ec12990_1337_1_128 (ec12990_1337_1_341 e)

private theorem ec12990_1337_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_89 e) ec12990_1337_1_157 → @Eq Real (ec12990_1337_1_89 e) (ec12990_1337_1_79 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_161 ec12990_1337_1_157) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (ec12990_1337_1_79 e) (ec12990_1337_1_89 e) ec12990_1337_1_161 ec12990_1337_1_157 (ec12990_1337_1_342 e)

private theorem ec12990_1337_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_78 (ec12990_1337_1_253 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_78 ec12990_1337_1_12 (ec12990_1337_1_253 e) (ec12990_1337_1_343 e)

private theorem ec12990_1337_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_78 ec12990_1337_1_12 (ec12990_1337_1_253 e) (ec12990_1337_1_343 e)

private theorem ec12990_1337_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_78 ec12990_1337_1_12 (ec12990_1337_1_253 e) (ec12990_1337_1_343 e)

private theorem ec12990_1337_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) ec12990_1337_1_165 → @Eq Real ec12990_1337_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_160 ec12990_1337_1_165) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e ec12990_1337_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) ec12990_1337_1_160 ec12990_1337_1_165 (ec12990_1337_1_349 e)

private theorem ec12990_1337_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_89 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_72 (ec12990_1337_1_89 e) (ec12990_1337_1_250 e) (ec12990_1337_1_348 e)

private theorem ec12990_1337_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_89 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_72 (ec12990_1337_1_89 e) (ec12990_1337_1_250 e) (ec12990_1337_1_348 e)

private theorem ec12990_1337_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_72 (ec12990_1337_1_250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_72 (ec12990_1337_1_89 e) (ec12990_1337_1_250 e) (ec12990_1337_1_348 e)

private theorem ec12990_1337_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_41 e) ec12990_1337_1_175 → @LE.le Real Real.instLE (ec12990_1337_1_89 e) (ec12990_1337_1_41 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_158 ec12990_1337_1_175) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e (ec12990_1337_1_89 e) (ec12990_1337_1_41 e) ec12990_1337_1_158 ec12990_1337_1_175 (ec12990_1337_1_352 e)

private theorem ec12990_1337_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_68 (ec12990_1337_1_245 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_68 ec12990_1337_1_13 (ec12990_1337_1_245 e) (ec12990_1337_1_354 e)

private theorem ec12990_1337_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_68 ec12990_1337_1_13 (ec12990_1337_1_245 e) (ec12990_1337_1_354 e)

private theorem ec12990_1337_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_68 ec12990_1337_1_13 (ec12990_1337_1_245 e) (ec12990_1337_1_354 e)

private theorem ec12990_1337_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1337_1_13) (Nat.mul (nat_lit 3) ec12990_1337_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_294 e ec12990_1337_1_13 ec12990_1337_1_154 (nat_lit 3) (ec12990_1337_1_357 e)

private theorem ec12990_1337_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_73 ec12990_1337_1_134 → @Eq Real ec12990_1337_1_13 ec12990_1337_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_153 ec12990_1337_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e ec12990_1337_1_13 ec12990_1337_1_73 ec12990_1337_1_153 ec12990_1337_1_134 (ec12990_1337_1_358 e)

private theorem ec12990_1337_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_64) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_64 ec12990_1337_1_67 (ec12990_1337_1_240 e) (ec12990_1337_1_356 e)

private theorem ec12990_1337_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_64) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_64 ec12990_1337_1_67 (ec12990_1337_1_240 e) (ec12990_1337_1_356 e)

private theorem ec12990_1337_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_64 (ec12990_1337_1_240 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_64 ec12990_1337_1_67 (ec12990_1337_1_240 e) (ec12990_1337_1_356 e)

private theorem ec12990_1337_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_12 ec12990_1337_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) (Nat.add ec12990_1337_1_156 ec12990_1337_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_286 e ec12990_1337_1_28 ec12990_1337_1_12 ec12990_1337_1_156 ec12990_1337_1_159 (ec12990_1337_1_359 e)

private theorem ec12990_1337_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_75 ec12990_1337_1_148 → @Eq Real ec12990_1337_1_75 ec12990_1337_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_151 ec12990_1337_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e ec12990_1337_1_67 ec12990_1337_1_75 ec12990_1337_1_151 ec12990_1337_1_148 (ec12990_1337_1_362 e)

private theorem ec12990_1337_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_60 (ec12990_1337_1_235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_60 ec12990_1337_1_15 (ec12990_1337_1_235 e) (ec12990_1337_1_363 e)

private theorem ec12990_1337_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_60 ec12990_1337_1_15 (ec12990_1337_1_235 e) (ec12990_1337_1_363 e)

private theorem ec12990_1337_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_60 ec12990_1337_1_15 (ec12990_1337_1_235 e) (ec12990_1337_1_363 e)

private theorem ec12990_1337_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_59 ec12990_1337_1_75 (ec12990_1337_1_222 e) (ec12990_1337_1_366 e)

private theorem ec12990_1337_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_59 ec12990_1337_1_75 (ec12990_1337_1_222 e) (ec12990_1337_1_366 e)

private theorem ec12990_1337_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_59 (ec12990_1337_1_222 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_59 ec12990_1337_1_75 (ec12990_1337_1_222 e) (ec12990_1337_1_366 e)

private theorem ec12990_1337_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) ec12990_1337_1_208 → @Eq Real ec12990_1337_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_150 ec12990_1337_1_208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e ec12990_1337_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) ec12990_1337_1_150 ec12990_1337_1_208 (ec12990_1337_1_367 e)

private theorem ec12990_1337_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_86 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1337_1_41 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_179 ec12990_1337_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_315 e (ec12990_1337_1_327 e)

private theorem ec12990_1337_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_179 ec12990_1337_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_373 e (ec12990_1337_1_61 e).2.1

private theorem ec12990_1337_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_52 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_53 (ec12990_1337_1_52 e) (ec12990_1337_1_204 e) (ec12990_1337_1_371 e)

private theorem ec12990_1337_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_52 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_53 (ec12990_1337_1_52 e) (ec12990_1337_1_204 e) (ec12990_1337_1_371 e)

private theorem ec12990_1337_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_53 (ec12990_1337_1_204 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_53 (ec12990_1337_1_52 e) (ec12990_1337_1_204 e) (ec12990_1337_1_371 e)

private theorem ec12990_1337_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_46 e) ec12990_1337_1_185 → @LE.le Real Real.instLE ec12990_1337_1_75 (ec12990_1337_1_46 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_147 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e ec12990_1337_1_75 (ec12990_1337_1_46 e) ec12990_1337_1_147 ec12990_1337_1_185 (ec12990_1337_1_369 e)

private theorem ec12990_1337_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_226) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_226 Bool.false (nat_lit 12799) (ec12990_1337_1_374 e)

private theorem ec12990_1337_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_47 (ec12990_1337_1_84 e) (ec12990_1337_1_189 e) (ec12990_1337_1_377 e)

private theorem ec12990_1337_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_47 (ec12990_1337_1_189 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_47 (ec12990_1337_1_84 e) (ec12990_1337_1_189 e) (ec12990_1337_1_377 e)

private theorem ec12990_1337_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_84 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_47 (ec12990_1337_1_84 e) (ec12990_1337_1_189 e) (ec12990_1337_1_377 e)

private theorem ec12990_1337_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_15 ec12990_1337_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) (Nat.add ec12990_1337_1_144 ec12990_1337_1_149) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_286 e (ec12990_1337_1_52 e) ec12990_1337_1_15 ec12990_1337_1_144 ec12990_1337_1_149 (ec12990_1337_1_375 e)

private theorem ec12990_1337_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_46 e) ec12990_1337_1_185 → @LE.le Real Real.instLE (ec12990_1337_1_52 e) (ec12990_1337_1_46 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_145 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e (ec12990_1337_1_52 e) (ec12990_1337_1_46 e) ec12990_1337_1_145 ec12990_1337_1_185 (ec12990_1337_1_376 e)

private theorem ec12990_1337_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1337_1_103 e) (ec12990_1337_1_114 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_166 ec12990_1337_1_174) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_335 e (ec12990_1337_1_314 e)

private theorem ec12990_1337_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e))) (Nat.add ec12990_1337_1_170 ec12990_1337_1_171) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_330 e (ec12990_1337_1_320 e)

private theorem ec12990_1337_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_108 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_36 (ec12990_1337_1_108 e) ec12990_1337_1_132 (ec12990_1337_1_381 e)

private theorem ec12990_1337_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_36 ec12990_1337_1_132 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_36 (ec12990_1337_1_108 e) ec12990_1337_1_132 (ec12990_1337_1_381 e)

private theorem ec12990_1337_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_108 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_36 (ec12990_1337_1_108 e) ec12990_1337_1_132 (ec12990_1337_1_381 e)

private theorem ec12990_1337_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) ec12990_1337_1_197 → @Eq Real (ec12990_1337_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_143 ec12990_1337_1_197) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) ec12990_1337_1_143 ec12990_1337_1_197 (ec12990_1337_1_382 e)

private theorem ec12990_1337_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_103 e) ec12990_1337_1_167 → @Eq Real (ec12990_1337_1_103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_224 ec12990_1337_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e)) (ec12990_1337_1_103 e) ec12990_1337_1_224 ec12990_1337_1_167 (ec12990_1337_1_386 e)

private theorem ec12990_1337_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_25 ec12990_1337_1_81 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_25 ec12990_1337_1_73 ec12990_1337_1_81 (ec12990_1337_1_388 e)

private theorem ec12990_1337_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_25 ec12990_1337_1_73 ec12990_1337_1_81 (ec12990_1337_1_388 e)

private theorem ec12990_1337_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_25 ec12990_1337_1_73 ec12990_1337_1_81 (ec12990_1337_1_388 e)

private theorem ec12990_1337_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_48 e (ec12990_1337_1_84 e)) ec12990_1337_1_209 → @Eq Real (ec12990_1337_1_108 e) (ec12990_1337_1_48 e (ec12990_1337_1_84 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_140 ec12990_1337_1_209) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_108 e) (ec12990_1337_1_48 e (ec12990_1337_1_84 e)) ec12990_1337_1_140 ec12990_1337_1_209 (ec12990_1337_1_387 e)

private theorem ec12990_1337_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_7 ec12990_1337_1_54 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_7 ec12990_1337_1_44 ec12990_1337_1_54 (ec12990_1337_1_392 e)

private theorem ec12990_1337_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_7 ec12990_1337_1_44 ec12990_1337_1_54 (ec12990_1337_1_392 e)

private theorem ec12990_1337_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_7 ec12990_1337_1_44 ec12990_1337_1_54 (ec12990_1337_1_392 e)

private theorem ec12990_1337_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) (Nat.mul (nat_lit 595) ec12990_1337_1_134) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_294 e ec12990_1337_1_73 ec12990_1337_1_134 (nat_lit 595) (ec12990_1337_1_393 e)

private theorem ec12990_1337_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_73)) (Nat.mul (nat_lit 100) ec12990_1337_1_133) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_288 e ec12990_1337_1_73 ec12990_1337_1_133 (nat_lit 100) (ec12990_1337_1_394 e)

private theorem ec12990_1337_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1337_1_75 (ec12990_1337_1_46 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_147 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_378 e (ec12990_1337_1_302 e)

private theorem ec12990_1337_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_147 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_401 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_1337_1_71 (ec12990_1337_1_30 e) (ec12990_1337_1_8 e ec_h0).1 ec12990_1337_1_69.1)

private theorem ec12990_1337_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_114 e) (ec12990_1337_1_48 e (ec12990_1337_1_98 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_173 ec12990_1337_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_318 e (ec12990_1337_1_344 e)

private theorem ec12990_1337_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1337_1_89 e) (ec12990_1337_1_41 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_158 ec12990_1337_1_175) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_355 e (ec12990_1337_1_308 e)

private theorem ec12990_1337_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e (nat_lit 1) ec12990_1337_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2764912037716400)) (ec12990_1337_1_396 e)

private theorem ec12990_1337_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e (nat_lit 1) ec12990_1337_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2764912037716400)) (ec12990_1337_1_396 e)

private theorem ec12990_1337_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_158 ec12990_1337_1_175) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_404 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_1337_1_80 e) (ec12990_1337_1_27 e) (ec12990_1337_1_14 e ec_h0) (ec12990_1337_1_83 e))

private theorem ec12990_1337_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_21 e) ec12990_1337_1_172 → @LE.le Real Real.instLE ec12990_1337_1_44 (ec12990_1337_1_21 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_127 ec12990_1337_1_172) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e ec12990_1337_1_44 (ec12990_1337_1_21 e) ec12990_1337_1_127 ec12990_1337_1_172 (ec12990_1337_1_397 e)

private theorem ec12990_1337_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) ec12990_1337_1_126 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_137 ec12990_1337_1_126) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_290 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) ec12990_1337_1_137 ec12990_1337_1_126 (ec12990_1337_1_400 e)

private theorem ec12990_1337_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1337_1_52 e) (ec12990_1337_1_46 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_145 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_384 e (ec12990_1337_1_302 e)

private theorem ec12990_1337_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 6710886387199)) ec12990_1337_1_217) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_217 Bool.false (nat_lit 6710886387199) (ec12990_1337_1_402 e ec_h0)

private theorem ec12990_1337_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_145 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_410 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_1337_1_42 e) (ec12990_1337_1_30 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec12990_1337_1_24 e) (ec12990_1337_1_6 e) (ec12990_1337_1_18 e ec_h0).2) (ec12990_1337_1_155 e ec_h0))

private theorem ec12990_1337_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_44 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add (nat_lit 0) ec12990_1337_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_44 (nat_lit 0) ec12990_1337_1_131 (ec12990_1337_1_292 e) (ec12990_1337_1_398 e)

private theorem ec12990_1337_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add (nat_lit 0) ec12990_1337_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_413 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec12990_1337_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) (Nat.mul (nat_lit 70) ec12990_1337_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_296 e (nat_lit 70) (ec12990_1337_1_405 e)

private theorem ec12990_1337_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1337_1_32) (Nat.mul (nat_lit 1048576) ec12990_1337_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_296 e (nat_lit 1048576) (ec12990_1337_1_405 e)

private theorem ec12990_1337_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_32)) (Nat.mul (nat_lit 100) ec12990_1337_1_124) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_288 e ec12990_1337_1_32 ec12990_1337_1_124 (nat_lit 100) (ec12990_1337_1_406 e)

private theorem ec12990_1337_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_105 e) (ec12990_1337_1_108 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_188 ec12990_1337_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_105 e) (ec12990_1337_1_108 e) ec12990_1337_1_188 ec12990_1337_1_138 (ec12990_1337_1_284 e ec12990_1337_1_115 (ec12990_1337_1_105 e) (ec12990_1337_1_277 e) (ec12990_1337_1_282 e)) (ec12990_1337_1_389 e)

private theorem ec12990_1337_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 102399)) ec12990_1337_1_219) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_219 Bool.false (nat_lit 102399) (ec12990_1337_1_407 e ec_h0)

private theorem ec12990_1337_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_188 ec12990_1337_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_418 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec12990_1337_1_102 e) (ec12990_1337_1_106 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec12990_1337_1_27 e) (ec12990_1337_1_70 e) (ec12990_1337_1_77 e) (ec12990_1337_1_102 e) (ec12990_1337_1_106 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec12990_1337_1_58 e (ec12990_1337_1_70 e)) (ec12990_1337_1_102 e) (ec12990_1337_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec12990_1337_1_27 e) (ec12990_1337_1_70 e) (ec12990_1337_1_65 e) (ec12990_1337_1_100 e) (ec12990_1337_1_116 e) (ec12990_1337_1_34 e) (ec12990_1337_1_74 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec12990_1337_1_27 e) ec12990_1337_1_32 (ec12990_1337_1_100 e) (ec12990_1337_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec12990_1337_1_100 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec12990_1337_1_70 e) (ec12990_1337_1_27 e) (ec12990_1337_1_100 e) (ec12990_1337_1_65 e) (ec12990_1337_1_116 e) (ec12990_1337_1_74 e) (ec12990_1337_1_34 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec12990_1337_1_27 e) (ec12990_1337_1_100 e) ec12990_1337_1_32 (ec12990_1337_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec12990_1337_1_100 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec12990_1337_1_106 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec12990_1337_1_19 (ec12990_1337_1_24 e))))

private theorem ec12990_1337_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_214) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_214 Bool.false (nat_lit 12799) (ec12990_1337_1_412 e ec_h0)

private theorem ec12990_1337_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add (nat_lit 0) ec12990_1337_1_125) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_290 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_32 (nat_lit 0) ec12990_1337_1_125 (ec12990_1337_1_292 e) (ec12990_1337_1_405 e)

private theorem ec12990_1337_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add (nat_lit 0) ec12990_1337_1_125) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_422 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec12990_1337_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_135 Bool.false (nat_lit 12799) (ec12990_1337_1_414 e)

private theorem ec12990_1337_1_425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_252 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_220 ec12990_1337_1_252) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_220 ec12990_1337_1_252 Bool.false Bool.false (ec12990_1337_1_411 e ec_h0)

private theorem ec12990_1337_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_67 ec12990_1337_1_152 → @Eq Real ec12990_1337_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_130 ec12990_1337_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_32) ec12990_1337_1_67 ec12990_1337_1_130 ec12990_1337_1_152 (ec12990_1337_1_417 e)

private theorem ec12990_1337_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_207 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_221 ec12990_1337_1_207) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_221 ec12990_1337_1_207 Bool.false Bool.false (ec12990_1337_1_419 e ec_h0)

private theorem ec12990_1337_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_212) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_212 Bool.false (nat_lit 12799) (ec12990_1337_1_420 e)

private theorem ec12990_1337_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 670981264469069)) ec12990_1337_1_129) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_129 Bool.true (nat_lit 670981264469069) (ec12990_1337_1_423 e)

private theorem ec12990_1337_1_430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_192 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_218 ec12990_1337_1_192) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_218 ec12990_1337_1_192 Bool.false Bool.true (ec12990_1337_1_421 e ec_h0)

private theorem ec12990_1337_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_141 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_136 ec12990_1337_1_141) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_136 ec12990_1337_1_141 Bool.true Bool.false (ec12990_1337_1_429 e)

private theorem ec12990_1337_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_239 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_215 ec12990_1337_1_239) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_215 ec12990_1337_1_239 Bool.false Bool.false (ec12990_1337_1_428 e)

private theorem ec12990_1337_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) (ec12990_1337_1_84 e)) (Nat.add ec12990_1337_1_175 ec12990_1337_1_142) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_310 e (ec12990_1337_1_380 e)

private theorem ec12990_1337_1_434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_160 ec12990_1337_1_165) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_351 e (ec12990_1337_1_339 e)

private theorem ec12990_1337_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_160 ec12990_1337_1_165) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_434 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec12990_1337_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_213) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_213 Bool.false (nat_lit 12799) (ec12990_1337_1_435 e)

private theorem ec12990_1337_1_437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_89 e) (ec12990_1337_1_79 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_161 ec12990_1337_1_157) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_347 e (ec12990_1337_1_353 e)

private theorem ec12990_1337_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_161 ec12990_1337_1_157) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_437 e (ec12990_1337_1_82 e).2

private theorem ec12990_1337_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_206 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_216 ec12990_1337_1_206) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_216 ec12990_1337_1_206 Bool.false Bool.false (ec12990_1337_1_436 e)

private theorem ec12990_1337_1_440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 102399)) ec12990_1337_1_210) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_210 Bool.false (nat_lit 102399) (ec12990_1337_1_438 e)

private theorem ec12990_1337_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_234 ec12990_1337_1_227) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_331 e (ec12990_1337_1_379 e)

private theorem ec12990_1337_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) (Nat.add ec12990_1337_1_156 ec12990_1337_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_364 e (ec12990_1337_1_350 e)

private theorem ec12990_1337_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1337_1_44 (ec12990_1337_1_21 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_127 ec12990_1337_1_172) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_408 e (ec12990_1337_1_321 e)

private theorem ec12990_1337_1_444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_127 ec12990_1337_1_172) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_443 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_1337_1_32 (ec12990_1337_1_9 e) (ec12990_1337_1_17 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec12990_1337_1_445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_224 ec12990_1337_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_391 e (ec12990_1337_1_332 e)

private theorem ec12990_1337_1_446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_224 ec12990_1337_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_445 e ((ec12990_1337_1_94 e).2.2.2.2.2.2.1 (ec12990_1337_1_196 e ec_h0))

private theorem ec12990_1337_1_447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_202) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_202 Bool.false (nat_lit 12799) (ec12990_1337_1_444 e ec_h0)

private theorem ec12990_1337_1_448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_243) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_243 Bool.false (nat_lit 12799) (ec12990_1337_1_446 e ec_h0)

private theorem ec12990_1337_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_261 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_244 ec12990_1337_1_261) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_244 ec12990_1337_1_261 Bool.false Bool.true (ec12990_1337_1_448 e ec_h0)

private theorem ec12990_1337_1_450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_75 ec12990_1337_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_151 ec12990_1337_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_365 e (ec12990_1337_1_370 e)

private theorem ec12990_1337_1_451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_151 ec12990_1337_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_450 e ec12990_1337_1_69.2

private theorem ec12990_1337_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_168 ec12990_1337_1_139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_345 e (ec12990_1337_1_399 e)

private theorem ec12990_1337_1_453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_168 ec12990_1337_1_139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_452 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec12990_1337_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 6710886387199)) ec12990_1337_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_200 Bool.false (nat_lit 6710886387199) (ec12990_1337_1_451 e)

private theorem ec12990_1337_1_455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_1337_1_203) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_203 Bool.false (nat_lit 99) (ec12990_1337_1_453 e)

private theorem ec12990_1337_1_456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) (Nat.add ec12990_1337_1_144 ec12990_1337_1_149) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_383 e (ec12990_1337_1_368 e)

private theorem ec12990_1337_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_79 e) ec12990_1337_1_43) (Nat.add ec12990_1337_1_162 ec12990_1337_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_346 e (ec12990_1337_1_416 e)

private theorem ec12990_1337_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_211 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_201 ec12990_1337_1_211) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_201 ec12990_1337_1_211 Bool.false Bool.false (ec12990_1337_1_454 e)

private theorem ec12990_1337_1_459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_13 ec12990_1337_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_153 ec12990_1337_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_360 e (ec12990_1337_1_393 e)

private theorem ec12990_1337_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_153 ec12990_1337_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_459 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec12990_1337_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 38399)) ec12990_1337_1_195) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_195 Bool.false (nat_lit 38399) (ec12990_1337_1_460 e)

private theorem ec12990_1337_1_462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_251 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_198 ec12990_1337_1_251) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_198 ec12990_1337_1_251 Bool.false Bool.false (ec12990_1337_1_461 e)

private theorem ec12990_1337_1_463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_130 ec12990_1337_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_426 e (ec12990_1337_1_361 e)

private theorem ec12990_1337_1_464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_130 ec12990_1337_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_463 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec12990_1337_1_67 ec12990_1337_1_32 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))

private theorem ec12990_1337_1_465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 6710886387199)) ec12990_1337_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_193 Bool.false (nat_lit 6710886387199) (ec12990_1337_1_464 e)

private theorem ec12990_1337_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_255 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_194 ec12990_1337_1_255) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_194 ec12990_1337_1_255 Bool.false Bool.false (ec12990_1337_1_465 e)

private theorem ec12990_1337_1_467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1337_1_85 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_79 e) ec12990_1337_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_184 ec12990_1337_1_199) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_290 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1337_1_85 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_79 e) ec12990_1337_1_43) ec12990_1337_1_184 ec12990_1337_1_199 (ec12990_1337_1_288 e (ec12990_1337_1_85 e) ec12990_1337_1_181 (nat_lit 65536) (ec12990_1337_1_284 e ec12990_1337_1_110 (ec12990_1337_1_85 e) (ec12990_1337_1_274 e) (ec12990_1337_1_301 e))) (ec12990_1337_1_457 e)

private theorem ec12990_1337_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_184 ec12990_1337_1_199) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_467 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec12990_1337_1_79 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec12990_1337_1_30 e) ec12990_1337_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec12990_1337_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 102399)) ec12990_1337_1_241) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_241 Bool.true (nat_lit 102399) (ec12990_1337_1_468 e)

private theorem ec12990_1337_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_242 ec12990_1337_1_257) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_242 ec12990_1337_1_257 Bool.true Bool.false (ec12990_1337_1_469 e)

private theorem ec12990_1337_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_137 ec12990_1337_1_126) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_409 e (ec12990_1337_1_415 e)

private theorem ec12990_1337_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_137 ec12990_1337_1_126) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_471 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec12990_1337_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 978)) ec12990_1337_1_190) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_190 Bool.true (nat_lit 978) (ec12990_1337_1_472 e)

private theorem ec12990_1337_1_474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_249 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_191 ec12990_1337_1_249) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_191 ec12990_1337_1_249 Bool.true Bool.false (ec12990_1337_1_473 e)

private theorem ec12990_1337_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_108 e) (ec12990_1337_1_48 e (ec12990_1337_1_84 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_140 ec12990_1337_1_209) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_395 e (ec12990_1337_1_433 e)

private theorem ec12990_1337_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_150 ec12990_1337_1_208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_372 e (ec12990_1337_1_442 e)

private theorem ec12990_1337_1_477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_150 ec12990_1337_1_208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_476 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec12990_1337_1_478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_136 ec12990_1337_1_141) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_431 e (ec12990_1337_1_424 e)

private theorem ec12990_1337_1_479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_140 ec12990_1337_1_209) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_475 e ((ec12990_1337_1_96 e).2.2.2.2.2.2.2.2.2.2.1 ((ec12990_1337_1_96 e).1 (ec12990_1337_1_146 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) (Nat.add ec12990_1337_1_56 ec12990_1337_1_66) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_77 e) (nat_lit 0) (ec12990_1337_1_29 ec12990_1337_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec12990_1337_1_118 e)) (ec12990_1337_1_121 e ec12990_1337_1_3 (ec12990_1337_1_77 e) (ec12990_1337_1_57 e) (ec12990_1337_1_123 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1337_1_118 e) ec12990_1337_1_56 ec12990_1337_1_66 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_1337_1_118 e) ec12990_1337_1_51 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_1337_1_118 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_42 e) (nat_lit 0) ec12990_1337_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_1337_1_118 e)) (ec12990_1337_1_120 e (nat_lit 1) (ec12990_1337_1_42 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec12990_1337_1_205 e)) (ec12990_1337_1_155 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1337_1_118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec12990_1337_1_42 e)) (ec12990_1337_1_77 e) ec12990_1337_1_50 ec12990_1337_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1337_1_118 e) (ec12990_1337_1_42 e) ec12990_1337_1_38 (nat_lit 200) (ec12990_1337_1_121 e (nat_lit 1) (ec12990_1337_1_42 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec12990_1337_1_205 e))) (ec12990_1337_1_120 e ec12990_1337_1_3 (ec12990_1337_1_77 e) (ec12990_1337_1_57 e) (ec12990_1337_1_123 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec12990_1337_1_77 e) (ec12990_1337_1_42 e) Bool.false (nat_lit 200) (nat_lit 0) (ec12990_1337_1_88 e)))))))

private theorem ec12990_1337_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_238) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_238 Bool.false (nat_lit 12799) (ec12990_1337_1_477 e)

private theorem ec12990_1337_1_481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_236) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_236 Bool.false (nat_lit 12799) (ec12990_1337_1_479 e ec_h0)

private theorem ec12990_1337_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_233 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_237 ec12990_1337_1_233) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_237 ec12990_1337_1_233 Bool.false Bool.false (ec12990_1337_1_481 e ec_h0)

private theorem ec12990_1337_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_221 ec12990_1337_1_207) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_427 e ec_h0 (ec12990_1337_1_447 e ec_h0)

private theorem ec12990_1337_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_143 ec12990_1337_1_197) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_390 e (ec12990_1337_1_456 e)

private theorem ec12990_1337_1_485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_143 ec12990_1337_1_197) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_484 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec12990_1337_1_77 e) (ec12990_1337_1_42 e) Bool.false (nat_lit 200) (nat_lit 1) (ec12990_1337_1_88 e) ((by decide +kernel))).1 (ec12990_1337_1_155 e ec_h0))

private theorem ec12990_1337_1_486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_230) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_230 Bool.false (nat_lit 12799) (ec12990_1337_1_485 e ec_h0)

private theorem ec12990_1337_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_216 ec12990_1337_1_206) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_439 e (ec12990_1337_1_455 e)

private theorem ec12990_1337_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_201 ec12990_1337_1_211) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_458 e (ec12990_1337_1_440 e)

private theorem ec12990_1337_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_194 ec12990_1337_1_255) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_466 e (ec12990_1337_1_441 e)

private theorem ec12990_1337_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_218 ec12990_1337_1_192) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_430 e ec_h0 (ec12990_1337_1_478 e)

private theorem ec12990_1337_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_264 ec12990_1337_1_266) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_264 ec12990_1337_1_266 Bool.false Bool.false (ec12990_1337_1_489 e)

private theorem ec12990_1337_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_258 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_248 ec12990_1337_1_258) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_248 ec12990_1337_1_258 Bool.true Bool.true (ec12990_1337_1_490 e ec_h0)

private theorem ec12990_1337_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_215 ec12990_1337_1_239) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_432 e (ec12990_1337_1_480 e)

private theorem ec12990_1337_1_494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_220 ec12990_1337_1_252) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_425 e ec_h0 (ec12990_1337_1_483 e ec_h0)

private theorem ec12990_1337_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_232 ec12990_1337_1_256) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_329 e (ec12990_1337_1_493 e)

private theorem ec12990_1337_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_198 ec12990_1337_1_251) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_462 e (ec12990_1337_1_487 e)

private theorem ec12990_1337_1_497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_263 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_260 ec12990_1337_1_263) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_260 ec12990_1337_1_263 Bool.false Bool.false (ec12990_1337_1_496 e)

private theorem ec12990_1337_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_237 ec12990_1337_1_233) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_482 e ec_h0 (ec12990_1337_1_486 e ec_h0)

private theorem ec12990_1337_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_191 ec12990_1337_1_249) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_474 e (ec12990_1337_1_488 e)

private theorem ec12990_1337_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_242 ec12990_1337_1_257) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_470 e (ec12990_1337_1_498 e ec_h0)

private theorem ec12990_1337_1_501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_271 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_269 ec12990_1337_1_271) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_269 ec12990_1337_1_271 Bool.true Bool.true (ec12990_1337_1_500 e ec_h0)

private theorem ec12990_1337_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_264 ec12990_1337_1_266) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_491 e (ec12990_1337_1_495 e)

private theorem ec12990_1337_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_260 ec12990_1337_1_263) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_497 e (ec12990_1337_1_494 e ec_h0)

private theorem ec12990_1337_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_297 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_275 ec12990_1337_1_297) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_275 ec12990_1337_1_297 Bool.false Bool.true (ec12990_1337_1_503 e ec_h0)

private theorem ec12990_1337_1_505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_248 ec12990_1337_1_258) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_492 e ec_h0 (ec12990_1337_1_499 e)

private theorem ec12990_1337_1_506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_279 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_270 ec12990_1337_1_279) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_270 ec12990_1337_1_279 Bool.true Bool.false (ec12990_1337_1_505 e ec_h0)

private theorem ec12990_1337_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_270 ec12990_1337_1_279) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_506 e ec_h0 (ec12990_1337_1_502 e)

private theorem ec12990_1337_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_299 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_298 ec12990_1337_1_299) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_298 ec12990_1337_1_299 Bool.true Bool.true (ec12990_1337_1_507 e ec_h0)

private theorem ec12990_1337_1_509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e)) → @LT.lt Real Real.instLT (ec12990_1337_1_99 e) (ec12990_1337_1_113 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec12990_1337_1_113 e) (ec12990_1337_1_99 e) h

private theorem ec12990_1337_1_510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (Nat.add ec12990_1337_1_298 ec12990_1337_1_299) (ec12990_1337_1_508 e ec_h0 (ec12990_1337_1_504 e ec_h0 (ec12990_1337_1_501 e ec_h0 (ec12990_1337_1_449 e ec_h0 (ec12990_1337_1_291 e ec12990_1337_1_247 ec12990_1337_1_225 Bool.false Bool.true (ec12990_1337_1_287 e ec12990_1337_1_246 Bool.false (nat_lit 12799) (ec12990_1337_1_403 e ((ec12990_1337_1_39 e (ec12990_1337_1_95 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_99 e) (ec12990_1337_1_113 e) ((ec12990_1337_1_94 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec12990_1337_1_27 e) ec12990_1337_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_9 e) (ec12990_1337_1_62 e ec_h0))) (ec12990_1337_1_509 e h))))) (ec12990_1337_1_287 e ec12990_1337_1_223 Bool.true (nat_lit 12799) (ec12990_1337_1_385 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec12990_1337_1_99 e) (ec12990_1337_1_113 e) (ec12990_1337_1_509 e h) (ec12990_1337_1_196 e ec_h0))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma demo_obstruction_s841_oai {A : e.FullMat ℂ}
    {X : e.Points} (hx : Lattice e.ℓ X) {pick : e.Idle × e.SubSamples ↪ e.Sector}
    (ha : ∀ i j, Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val
      (pick (i,j)) (X (e.front j)))
    (hd : CloseDown G 0 0 (e.setup.threshold e.quota) A) : False := by
  have small : e.ℓ ≤ e.quota / e.k := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec12990_1245_1_4 e) (ec12990_1245_1_80 e)) (ec12990_1245_1_215 e ec_h0)))
  have width : (e.k:ℝ) * e.deg ≤ e.quota := by
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e)) (ec12990_1337_1_510 e ec_h0)))
  exact hd.obstruction {
    y' := Mon.val
    y := Mon.val
    m' := Mon.val
    m := Mon.val
    states m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    memory m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    J := e.SubSamples
    pick := pick
    inj := pick.injective
    sample _ := X ∘ e.front
    action := ha
    solves _ := (hx.solves e.degree_lt_edge).mono (by
      
        exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) (ec12990_1786_1_1937_s841 e ec_h0))))
    size _ j l := ((hx.bound (e.front j)).mono small) l
    sufficient := e.quota_pos.le
    widths := ⟨e.deg,width,Mon.le,Mon.le⟩
    sectors := e.sectors_quota_s841
    stateIn := e.Y_quota_s841 e.edge_le_deg
    stateOut := e.Y_quota_s841 le_rfl
    memIn := e.M_quota_s841 e.edge_le_deg
    memOut := e.M_quota_s841 le_rfl
  }

end Demo

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction_s841_oai
