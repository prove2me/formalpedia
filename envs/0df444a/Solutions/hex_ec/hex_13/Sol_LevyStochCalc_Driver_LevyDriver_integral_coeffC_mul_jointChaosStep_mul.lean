-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.integral_coeffC_mul_jointChaosStep_mul
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:46:32.760052+00:00
-- url     : https://prove2.me/submissions/51317465-7129-4d5b-b082-2c3ccdb86d8d

import Definitions.hex_54.hex_69.Def_LevyStochCalc_Driver_JointChaosComplex_F001
import Theorems.hex_5c.hex_cf.Thm_LevyStochCalc_Driver_LevyDriver_integral_coeff_mul_jointChaosStep_mul
import Theorems.hex_03.hex_61.Thm_LevyStochCalc_Driver_LevyDriver_memLp_two_jointChaosStep

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Complex-scaled total-degree blocks of a step of a Lévy driver

For a step `(a, b]` of a Lévy driver and a family of complex numbers indexed by the bidegrees and
constant in the sample point, the block of total degree `e` is the sum, over the bidegrees
`(n, m)` with `n + m = e`, of the joint chaos elements of that bidegree scaled by those numbers.
Such a block is square integrable over a mark set of finite intensity, its complex conjugate is
the block of the conjugate scalars, and blocks of different total degree are orthogonal; at equal
total degree the bilinear pairing and the second moment of the modulus are the bidegree sums of
the products of the scalars against `n! τ ^ n m! λ ^ m`, for `τ = b - a` and `λ = (b - a) ν(A)`.
Against a bounded complex coefficient strongly measurable for the joint filtration at `a`, the
node preceding the step, the pairing of two joint chaos elements, and hence of two blocks, is the
mean of the coefficient times the bidegree pairing. Through `(ℑz)² = (‖z‖² − ℜ z²)/2` that
factorisation turns into the second moment of the imaginary part of the product of such a
coefficient with a block, read off the second moments of the two factors.

## Main definitions

* `LevyStochCalc.Driver.LevyDriver.jointChaosBlockC` — the block of total degree `e` of a step at
  complex scalars.

## Main statements

* `LevyStochCalc.Driver.LevyDriver.integral_jointChaosBlockC_mul` — the pairing of two
  complex-scaled blocks of a step.
* `LevyStochCalc.Driver.LevyDriver.integral_jointChaosBlockC_sq` — the bilinear second moment of
  a complex-scaled block.
* `LevyStochCalc.Driver.LevyDriver.integral_norm_sq_jointChaosBlockC` — the second moment of the
  modulus of a complex-scaled block.
* `LevyStochCalc.Driver.LevyDriver.integral_coeffC_mul_jointChaosBlockC_mul` — the pairing of two
  complex-scaled blocks against a bounded complex coefficient measurable at the node preceding
  the step.
* `LevyStochCalc.Driver.LevyDriver.integral_sq_im_coeffC_mul_jointChaosBlockC` — the second
  moment of the imaginary part of such a coefficient times a block.
-/

namespace LevyStochCalc.Driver.LevyDriver

open MeasureTheory ProbabilityTheory LevyStochCalc.Probability LevyStochCalc.Poisson Finset
open scoped NNReal ENNReal

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}


theorem _root_.solution (D : LevyDriver.{u, v, w} P d ν) (j : Fin d)
    {a b : ℝ≥0} (hab : a < b) {A : Set E} (hA : MeasurableSet A) (hAν : ν A ≠ ⊤)
    {c : Ω → ℂ} (hc : StronglyMeasurable[D.filtration (a : ℝ)] c) {Cb : ℝ}
    (hcb : ∀ ω, ‖c ω‖ ≤ Cb) (n m n' m' : ℕ) :
    ∫ ω, c ω * ((D.jointChaosStep j n m a b A ω
        * D.jointChaosStep j n' m' a b A ω : ℝ) : ℂ) ∂P
      = (∫ ω, c ω ∂P) * (((if n = n' then (n.factorial : ℝ) * ((b : ℝ) - (a : ℝ)) ^ n else 0)
          * (if m = m' then (m.factorial : ℝ)
              * (((b : ℝ) - (a : ℝ)) * (ν A).toReal) ^ m else 0) : ℝ) : ℂ) := by
  classical
  set L : ℝ := (if n = n' then (n.factorial : ℝ) * ((b : ℝ) - (a : ℝ)) ^ n else 0)
      * (if m = m' then (m.factorial : ℝ)
          * (((b : ℝ) - (a : ℝ)) * (ν A).toReal) ^ m else 0) with hL
  have hm : (D.filtration (a : ℝ) : MeasurableSpace Ω) ≤ ‹MeasurableSpace Ω› := D.filtration.le _
  have hJJ : Integrable (fun ω => D.jointChaosStep j n m a b A ω
      * D.jointChaosStep j n' m' a b A ω) P :=
    (D.memLp_two_jointChaosStep j hab.le hA hAν n m).integrable_mul
      (D.memLp_two_jointChaosStep j hab.le hA hAν n' m')
  have hcre : StronglyMeasurable[D.filtration (a : ℝ)] (fun ω => (c ω).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hc
  have hcim : StronglyMeasurable[D.filtration (a : ℝ)] (fun ω => (c ω).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hc
  have hbre : ∀ ω, ‖(c ω).re‖ ≤ Cb := fun ω =>
    (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm (c ω)).trans (hcb ω)
  have hbim : ∀ ω, ‖(c ω).im‖ ≤ Cb := fun ω =>
    (Real.norm_eq_abs _ ▸ Complex.abs_im_le_norm (c ω)).trans (hcb ω)
  have hre := D.integral_coeff_mul_jointChaosStep_mul j hab hA hAν hcre hbre n m n' m'
  have him := D.integral_coeff_mul_jointChaosStep_mul j hab hA hAν hcim hbim n m n' m'
  rw [← hL] at hre him
  have hintre : Integrable (fun ω => (c ω).re * (D.jointChaosStep j n m a b A ω
      * D.jointChaosStep j n' m' a b A ω)) P :=
    hJJ.bdd_mul (hcre.mono hm).aestronglyMeasurable (Filter.Eventually.of_forall hbre)
  have hintim : Integrable (fun ω => (c ω).im * (D.jointChaosStep j n m a b A ω
      * D.jointChaosStep j n' m' a b A ω)) P :=
    hJJ.bdd_mul (hcim.mono hm).aestronglyMeasurable (Filter.Eventually.of_forall hbim)
  have hc_int : Integrable c P :=
    Integrable.mono' (integrable_const Cb) (hc.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall hcb)
  have hpt : ∀ ω : Ω, c ω * ((D.jointChaosStep j n m a b A ω
        * D.jointChaosStep j n' m' a b A ω : ℝ) : ℂ)
      = (((c ω).re * (D.jointChaosStep j n m a b A ω
          * D.jointChaosStep j n' m' a b A ω) : ℝ) : ℂ)
        + (((c ω).im * (D.jointChaosStep j n m a b A ω
            * D.jointChaosStep j n' m' a b A ω) : ℝ) : ℂ) * Complex.I := by
    intro ω
    conv_lhs => rw [← Complex.re_add_im (c ω)]
    push_cast
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [integral_add (f := fun ω => (((c ω).re * (D.jointChaosStep j n m a b A ω
      * D.jointChaosStep j n' m' a b A ω) : ℝ) : ℂ))
    (g := fun ω => (((c ω).im * (D.jointChaosStep j n m a b A ω
      * D.jointChaosStep j n' m' a b A ω) : ℝ) : ℂ) * Complex.I)
    (hintre.ofReal) ((hintim.ofReal).mul_const Complex.I)]
  rw [integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hre, him]
  have hcc : (∫ ω, c ω ∂P) = ((∫ ω, (c ω).re ∂P : ℝ) : ℂ)
      + ((∫ ω, (c ω).im ∂P : ℝ) : ℂ) * Complex.I := by
    have h1 : ∫ ω, (c ω).re ∂P = (∫ ω, c ω ∂P).re :=
      Complex.reCLM.integral_comp_comm hc_int
    have h2 : ∫ ω, (c ω).im ∂P = (∫ ω, c ω ∂P).im :=
      Complex.imCLM.integral_comp_comm hc_int
    rw [h1, h2, Complex.re_add_im]
  rw [hcc]
  push_cast
  ring
end LevyStochCalc.Driver.LevyDriver
