-- Prove2me | solution 1 for MindUploadingTheory.mut22_four_readouts_recover_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:09:59.883517+00:00
-- url     : https://prove2.me/submissions/4b2948ac-17f2-48ca-ae6b-35ff8be782b2

import Definitions.hex_5d.hex_e6.Def_MUT_ShortTermSynapse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MindUploadingTheory

theorem solution (p : MUT_STPParameter) (hp : MUT_STPValid p)
    (hw : 0 < p.weight) (hU : 0 < p.release) (d : ℝ) (hd : 0 < d) :
    let y := MUT_STPReadout p d
    let q := y 1
    let D₁ := q - y 2
    let D₂ := q - y 3
    0 < D₂ ∧ D₂ < D₁ ∧ 0 < q ∧
    p.release = D₁^2 / (q * D₂) ∧
    p.weight = q^2 * D₂ / D₁^2 ∧
    p.recovery = -d / Real.log (D₂ / D₁) ∧
    p.initial = y 0 / q := by
  have hτ : 0 < p.recovery := hp.2.2.2.1
  let Q := p.weight * p.release
  let e := Real.exp (-d / p.recovery)
  let A := Q * p.release * e
  let B := A * e
  have hQ : 0 < Q := mul_pos hw hU
  have he : 0 < e := Real.exp_pos _
  have he1 : e < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos hd) hτ)
  have hA : 0 < A := mul_pos (mul_pos hQ hU) he
  have hB : 0 < B := mul_pos hA he
  have hBA : B < A := by simpa only [B, mul_one] using mul_lt_mul_of_pos_left he1 hA
  have h0 : MUT_STPReadout p d 0 = Q * p.initial := by
    simp [MUT_STPReadout, MUT_STPAmplitude, Q]
  have h1 : MUT_STPReadout p d 1 = Q := by
    simp [MUT_STPReadout, MUT_STPAmplitude, Q]
  have h2 : MUT_STPReadout p d 1 - MUT_STPReadout p d 2 = A := by
    simp [MUT_STPReadout, MUT_STPAmplitude, MUT_STPNext, A, Q, e]
    ring
  have hdouble : Real.exp (-(2*d) / p.recovery) = e * e := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : MUT_STPReadout p d 1 - MUT_STPReadout p d 3 = B := by
    simp [MUT_STPReadout, MUT_STPAmplitude, MUT_STPNext, B, A, Q, hdouble]
    ring
  dsimp only
  rw [h2, h3, h0, h1]
  have hr : B / A = e := (div_eq_iff hA.ne').mpr (by dsimp [B]; ring)
  refine ⟨hB, hBA, hQ, ?_, ?_, ?_, ?_⟩
  · apply (eq_div_iff (mul_ne_zero hQ.ne' hB.ne')).mpr
    dsimp [A, B]
    ring
  · apply (eq_div_iff (pow_ne_zero 2 hA.ne')).mpr
    dsimp [B, A, Q]
    ring
  · rw [hr]
    change p.recovery = -d / Real.log (Real.exp (-d / p.recovery))
    rw [Real.log_exp]
    have hh : (-d / p.recovery) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd.ne') hτ.ne'
    exact (eq_div_iff hh).mpr (by rw [mul_comm, div_mul_cancel₀ _ hτ.ne'])
  · exact (eq_div_iff hQ.ne').mpr (mul_comm _ _)
