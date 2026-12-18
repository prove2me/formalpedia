-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.Chunk.all_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:36:41.965363+00:00
-- url     : https://prove2.me/submissions/587c7aca-1f2d-49ed-9723-d26eb3f7ebf4

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Cubic
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary cubic forms

Polynomial identities in a normalization useful for Mordell's correspondence.
In addition to the cubic `F`, we use the Hessian quadratic form `H` and the
associated cubic `G`. Our main tool is a two-vector identity `bracket` expressing
the determinant of the values of `F,G` on a pair in terms of the Hessian and the
determinant of the pair.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell

variable {R : Type*} [CommRing R]

namespace Cubic

variable (f : Cubic R)

variable (hf : f.Valid) (p q t : R × R)

theorem polar :
    f.H t * f.h p q = f.h p t * f.h q t - f.disc * det p t * det q t := by
  unfold H h disc det
  grobner

theorem dot_sq :
    f.h p q ^ 2 = f.H p * f.H q + f.disc * det p q ^ 2 := by
  have := f.polar p p q
  unfold H at *
  grobner

namespace Valid
variable {f}
include hf

theorem bracket :
    f.F q * f.G p - f.F p * f.G q =
      det p q * (3 * f.H p * f.H q + 4 * f.disc * det p q ^ 2) := by
  unfold F G H h adj disc A C det
  unfold Valid at hf
  grobner

theorem syzygy :
    f.G p ^ 2 = f.H p ^ 3 + f.disc * f.F p ^ 2 := by
  unfold F G H h adj disc A C
  unfold Valid at hf
  grobner

end Valid

theorem F_one : f.F (1, 0) = f.a := by unfold F; grobner
theorem H_one : f.H (1, 0) = f.A := by simp [H, h]

end Cubic

end OAI.NumberTheory.Beal.Mordell
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Bounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Archimedean certificate tests

Again `t` solves `F(t) = T`. To use the determinant lower bound we need
archimedean control. We have an upper bound on `H(t)`, so often it's enough
to use the simple radial idea:

* `radial`: given a witness vector `p` short relative to the lower bound on
  `|det(p,t)|`, we improve a *lower* bound for `H(t)`. A convenient proxy for
  length is `score`, homogeneous of degree six.

To go higher when that fails:

* `angular`: given one or three witnesses `p` with `F(p)` small, we exclude a
  positive interval for `H(t)`. Indeed the cubic values being too small forces
  `(3 H(p) H(t) + 4 z det(p,t)²)² < (H(p) H(t))²` by the bracket identity, where `z`
  is the (normalized) discriminant. This contradicts `z ≥ 0`. For `z < 0`,
  this amounts to `p` forming an angle over 45° with `t`, unoriented in the
  Hessian metric. We use three witnesses well spread out so that doesn't work.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell.Cubic

namespace Valid

variable {f : Cubic ℤ} (hf : f.Valid) {p t : ℤ × ℤ}
include hf

theorem score_eq :
    f.score p = f.G p ^ 2 + |f.disc| * f.F p ^ 2 := by
  rw [score, hf.syzygy]
  grobner

theorem score_bound :
    (|f.disc| * det p t ^ 2) ^ 3 ≤ f.score p * f.score t := by
  rcases le_total f.disc 0 with hz|hz
  · rw [score, score, abs_of_nonpos hz, add_neg_cancel, zero_mul, add_zero, zero_mul,
      add_zero, ← mul_pow]
    exact (show Odd 3 by decide).pow_le_pow.mpr
      (by linarith only [f.dot_sq p t, sq_nonneg (f.h p t)])
  · rw [hf.score_eq, hf.score_eq, abs_of_nonneg hz]
    calc
      _ = (f.disc * det p t ^ 2) * (f.disc * det p t ^ 2) ^ 2 := by grobner
      _ ≤ (f.disc * det p t ^ 2) * (3 * f.H p * f.H t + 4 * f.disc * det p t ^ 2) ^ 2 := by
        gcongr
        linarith only [f.dot_sq p t, sq_nonneg (f.h p t)]
      _ = f.disc * (f.F t * f.G p - f.F p * f.G t) ^ 2 := by rw [hf.bracket]; grobner
      _ ≤ _ := by
        linarith only [sq_nonneg (f.G p * f.G t + f.disc * f.F p * f.F t)]

end Valid

end OAI.NumberTheory.Beal.Mordell.Cubic
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Congruence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence conditions

Given a witness vector `p`, bound `|det(p,t)|` from below: `det_lower`.
This uses the bracket identity and that `t` solves

    F(t) = T := |z|^m

with `z` the (normalized) discriminant and `H(t)` invertible mod `z`. In
essence, the two vectors must have the same direction modulo the gcd of `T`
and `F(p)`, with losses controlled by `H(p)` and the number 3.

We also collect a couple necessary conditions not involving the witness.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell

open Cubic

namespace Case

variable {f : Cubic ℤ} {m : ℕ} {t p : ℤ × ℤ}

private theorem pow_cancel {D n a b : ℤ} (ha : n ∣ D * (a - b)) (hb : n ∣ b ^ m) :
    n ∣ D * a ^ m := by
  rw [← sub_add_cancel (a ^ m) (b ^ m), mul_add]
  exact dvd_add (ha.trans (mul_dvd_mul_left _ (sub_dvd_pow_sub_pow a b m)))
    (dvd_mul_of_dvd_right hb _)

theorem det_congruence (h : Case f m t) {n k : ℤ}
    (hnt : n ∣ f.F t) (hnp : n ∣ f.F p) (hk : 3 ∣ k * det p t) :
    n ∣ 3 * (k * f.H p) ^ m * det p t := by
  let D := det p t
  obtain ⟨u, hu⟩ := hk
  have hz : n ∣ f.disc ^ m := by
    rwa [h.value, ← abs_pow, dvd_abs] at hnt
  -- Cancel the unit H(t), then the nilpotent remainder via power m.
  have hc : IsCoprime n (f.H t ^ m) :=
    h.cop.symm.pow.of_isCoprime_of_dvd_left hz
  apply hc.dvd_of_dvd_mul_right
  rw [show 3 * _ * D * _ = 3 * D * (k * f.H p * f.H t) ^ m by
        rw [mul_pow (k * f.H p)]
        grobner]
  apply pow_cancel (b := f.disc * (-4 * D * u))
  · rw [show 3 * D * _ = k * (f.F t * f.G p - f.F p * f.G t) by
          rw [h.valid.bracket p t]
          dsimp only [D]
          grobner]
    exact dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_left hnt _) (dvd_mul_of_dvd_left hnp _)) _
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left hz _

end Case

end OAI.NumberTheory.Beal.Mordell
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Axis
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Sharpening on the axis (leading coefficient zero). Here the radial test
with witness (1,0) already handles large discriminants. We do the estimate
symbolically to save most of the enumeration in this family.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

open Cubic

variable {f : Cubic ℤ} {m : ℕ} {t : ℤ × ℤ}

private theorem score_upper (h : Case f m t) :
    f.score t < (2 ^ 65) ^ 3 := by
  have he : |f.disc| * (f.F t) ^ 2 ≤ 2 ^ 167 := by
    rw [h.value, ← pow_mul, ← pow_succ', mul_comm m]
    exact h.small
  rw [score]
  calc
    _ ≤ (2 ^ 64) ^ 3 + (|f.disc| + |f.disc|) * (f.F t) ^ 2 :=
      add_le_add ((show Odd 3 by decide).pow_le_pow.mpr h.upper)
        (mul_le_mul_of_nonneg_right (add_le_add_left (le_abs_self _) _) (sq_nonneg _))
    _ < _ := by rw [add_mul]; omega

theorem Case.axis (h : Case f m t) (ha : f.a = 0) :
    |f.disc| ≤ 204 * f.b ^ 2 := by
  have he : f.A = f.b ^ 2 := by simp [A, ha]
  rw [← he]
  have hb : 0 < f.b := by have := h.normal.shear; omega
  have hp : 0 < f.A := he.symm ▸ by positivity
  have hv : 0 < f.F t := by rw [h.value]; exact pow_pos (by have := h.two; omega) _

  by_contra! big
  let D := det (1, 0) t
  have hd : D ≠ 0 := by
    intro hz
    have : t.2 = 0 := by simpa [D, det] using hz
    exact hv.ne' (by simp [F, this, ha])

  have hdet : 68 ^ 5 ≤ 3 * |D| := by
    apply (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 68) h.five).trans
    apply le_of_mul_le_mul_right _ (show 0 < (3 * f.A) ^ m from by positivity)
    calc
      _ = (204 * f.A) ^ m := by rw [← mul_pow, ← mul_assoc]; rfl
      _ ≤ f.F t := h.value.symm ▸ pow_le_pow_left₀ (by positivity) big.le _
      _ ≤ _ := by
        apply Int.le_of_dvd (by positivity)
        rw [mul_right_comm, ← abs_of_pos (by positivity : 0 < 3 * (3 * f.A) ^ m), ← abs_mul, dvd_abs]
        have hdiv := h.det_congruence (p := (1, 0)) dvd_rfl (by simp [F_one, ha]) (dvd_mul_right ..)
        rwa [H_one] at hdiv

  exact lt_irrefl _ (calc
    (f.A * 2 ^ 65) ^ 3 ≤ (|f.disc| * D ^ 2) ^ 3 := by
      have hd2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 480000000) (show _ ≤ |D| by omega) 2
      rw [sq_abs] at hd2
      gcongr ?_ ^ _
      exact (show _ ≤ (204 * f.A) * 480000000 ^ 2 by omega).trans (by gcongr)
    _ ≤ _ := h.valid.score_bound
    _ < _ := by
      rw [show f.score (1, 0) = f.A ^ 3 by simp [score, F_one, H_one, ha], mul_pow]
      exact mul_lt_mul_of_pos_left (score_upper h) (by positivity))

end OAI.NumberTheory.Beal.Mordell
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Key
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cubic enumeration key

We encode the necessary coefficient bounds as conditions on a mixed-radix key.
Each of its four digits depends only on the corresponding prefix of coefficients,
and is monotone in the current coefficient. This makes it easy to chunk a proof by
key interval, cutting each coefficient loop to just the necessary range.

The subtle digit is the last one, bounding `d` implicitly. The raw expression
for `4 disc` is quadratic in `d`, but normality forces `g ≥ 0`, i.e. we're in the
increasing part.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell

namespace Enumeration

private theorem monoD (a b c : ℤ) : Monotone (digitD a b c) := by
  intro d e h
  have hs : slope a b c e - slope a b c d = (e - d) * a ^ 2 := by unfold slope twiceB; grobner
  have ht : slope a b c d ≤ slope a b c e := sub_nonneg.mp
    (hs.symm ▸ mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
  have hr : raw a b c e - raw a b c d = (e - d) * (slope a b c d + slope a b c e) := by
    unfold raw slope twiceB
    grobner
  unfold digitD
  split
  · split
    · exact le_rfl
    · exact le_max_left ..
  · rw [ite_eq_right (by omega)]
    have : raw a b c d ≤ raw a b c e :=
      sub_nonneg.mp (hr.symm ▸ mul_nonneg (by omega) (by omega))
    omega

end Enumeration

open Enumeration

theorem Case.steps {f : Cubic ℤ} {m : ℕ} {t : ℤ × ℤ} (h : Case f m t) :
    Step 3750000000 25 id f.a (key f) (suffixB f) ∧
    Step 150000000 (limitB f.a) (digitB f.a) f.b (suffixB f) (suffixC f) ∧
    Step 300000 (limitC f.a f.b) (digitC f.a f.b) f.c (suffixC f) (suffixD f) ∧
    Step 1 (limitD f.a f.b) (digitD f.a f.b f.c) f.d (suffixD f) 0 := by
  have hz : |f.disc| < 37170 := by
    by_contra! hn
    apply h.small.not_gt
    calc
      _ < (37170:ℤ) ^ 11 := by decide
      _ ≤ |f.disc| ^ 11 := pow_le_pow_left₀ (by decide) hn _
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by have := h.five; omega)
  have ha : f.a < 25 := by
    by_contra! hn
    have := pow_le_pow_left₀ (by decide) hn 4
    have := h.normal.shortF
    omega
  have hA : |f.A| < 223 := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (by decide) hn 2
    rw [sq_abs] at hsq
    have := h.normal.shortH
    omega
  rw [abs_lt] at hA hz
  have hb : f.a = 0 → f.b < 15 := by
    intro he
    by_contra! hn
    have := pow_le_pow_left₀ (by decide) hn 2
    rw [Cubic.A, he, zero_mul] at hA
    omega
  have shear := h.normal.shear
  have ha0 : 0 ≤ f.a := by omega
  have db : 0 ≤ digitB f.a f.b ∧ digitB f.a f.b < limitB f.a ∧ limitB f.a ≤ 24 := by
    unfold digitB limitB
    split <;> omega
  have dc : 0 ≤ digitC f.a f.b f.c ∧ digitC f.a f.b f.c < limitC f.a f.b ∧
      limitC f.a f.b ≤ 445 := by
    unfold digitC limitC
    unfold Cubic.A at hA
    split <;> omega
  have d : (0 ≤ suffixD f ∧ suffixD f < limitD f.a f.b) ∧ suffixD f < 297353 := by
    unfold suffixD limitD offset
    split
    · have := abs_le.mp (h.axis (by assumption))
      omega
    · omega
  refine ⟨⟨rfl, ⟨ha0, ha⟩, by unfold suffixB suffixC; omega, monotone_id⟩,
    ⟨rfl, ⟨db.1, db.2.1⟩, by unfold suffixC; omega, ?_⟩,
    ⟨rfl, ⟨dc.1, dc.2.1⟩, by omega, ?_⟩, ?_⟩
  · intro x y hxy
    unfold digitB
    split <;> omega
  · intro x y hxy
    have := mul_le_mul_of_nonneg_left hxy ha0
    unfold digitC
    split <;> omega
  · have eq : digitD f.a f.b f.c f.d = suffixD f := by
      have hv := h.valid
      unfold Cubic.Valid at hv
      have hg : slope f.a f.b f.c f.d = 2 * f.g := by
        unfold Enumeration.slope twiceB Cubic.g Cubic.A
        grobner
      have hd : raw f.a f.b f.c f.d = 4 * f.disc := by
        unfold raw twiceB Cubic.disc Cubic.A Cubic.C
        grobner
      have := h.normal.ga
      unfold digitD
      unfold suffixD at d ⊢
      split <;> omega
    exact ⟨by omega, by omega, by decide, monoD ..⟩

theorem Chunk.all_q852_oai (hc : Chunk 0 93750000000) : Exclusion := by
  intro f m t h
  apply hc h
  obtain ⟨he, hx, ht, _⟩ := h.steps.1
  omega

end OAI.NumberTheory.Beal.Mordell
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.Chunk.all_q852_oai := @OAI.NumberTheory.Beal.Mordell.Chunk.all_q852_oai
