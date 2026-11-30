-- Prove2me | solution 1 for XerothNullConeClosedCut.weighted_probe_leakage_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T01:18:15.270571+00:00
-- url     : https://prove2.me/submissions/09dd7b0a-3cb2-4b9c-9fd9-f00f371c58a7

import Mathlib

open Matrix ComplexConjugate

/-- Two positive cap weights, arbitrary multiplicity projections in the two area bands,
    and the relative phase of the boost. The projection blocks need not commute. -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℂ) (hP : Pᴴ = P) (hQ : Qᴴ = Q) (iP : P * P = P) (iQ : Q * Q = Q)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (z : ℂ) (hz : ‖z‖ = 1) (hphase : z.re < 1)
    (hmass : 0 < a * P.trace.re + b * Q.trace.re) :
    let M := a * P.trace.re + b * Q.trace.re
    let A := (1 - Q) * P
    let B := (1 - P) * Q
    let loss := a * (Aᴴ * A).trace.re + b * (Bᴴ * B).trace.re
    let boosted := Real.sqrt a * Real.sqrt b *
      ((1-z) * (Pᴴ * Q).trace + (1-conj z) * (Qᴴ * P).trace).re
    let δ := 2 * Real.sqrt a * Real.sqrt b * (1-z.re) / (a+b)
    0 < δ ∧ boosted / M = δ * (1-loss/M) ∧
    boosted - δ/2*M = δ*(M/2-loss) ∧
    (boosted - δ/2*M ≤ 0 ↔ M/2 ≤ loss) := by
  dsimp only
  have diffId (X Y : Matrix ι ι ℂ) (hX : Xᴴ = X) (hY : Yᴴ = Y)
      (ix : X * X = X) (iy : Y * Y = Y) :
      ((((1-Y)*X)ᴴ * ((1-Y)*X)).trace) = X.trace - (X * Y).trace := by
    have comp : (1-Y) * (1-Y) = 1-Y := by simp only [sub_mul, mul_sub, one_mul, mul_one, iy, sub_self, sub_zero]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hX, hY]
    calc
      _ = ((X * ((1-Y) * (1-Y))) * X).trace := by noncomm_ring
      _ = (X * (X * (1-Y))).trace := by rw [comp, Matrix.trace_mul_comm]
      _ = X.trace - (X * Y).trace := by rw [← Matrix.mul_assoc, ix, mul_sub, mul_one, Matrix.trace_sub]
  have cycle := Matrix.trace_mul_comm P Q
  have realCross : conj ((P * Q).trace) = (P * Q).trace := by
    change star ((P * Q).trace) = _
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hQ, hP, ← cycle]
  have him : (P*Q).trace.im = 0 := by
    have h := congrArg Complex.im realCross
    simp at h
    linarith
  rw [diffId P Q hP hQ iP iQ, diffId Q P hQ hP iQ iP, hP, hQ, ← cycle]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im, him, mul_zero, sub_zero]
  have hsum : 0 < a+b := by positivity
  have hd : 0 < 2 * Real.sqrt a * Real.sqrt b * (1-z.re)/(a+b) := by positivity
  refine ⟨hd, ?_, ?_, ?_⟩
  · field_simp [hmass.ne', hsum.ne']; ring
  · field_simp [hsum.ne']; ring
  · have ident : Real.sqrt a * Real.sqrt b * ((1-z.re) * (P*Q).trace.re + (1-z.re)*(P*Q).trace.re) -
        (2 * Real.sqrt a * Real.sqrt b * (1-z.re)/(a+b))/2 * (a * P.trace.re+b*Q.trace.re) =
        (2 * Real.sqrt a * Real.sqrt b * (1-z.re)/(a+b)) * ((a * P.trace.re+b*Q.trace.re)/2 -
           (a * (P.trace.re-(P*Q).trace.re)+b*(Q.trace.re-(P*Q).trace.re))) := by field_simp [hsum.ne']; ring
    rw [ident]
    constructor
    · intro h; by_contra! hn; exact (not_lt_of_ge h) (mul_pos hd (sub_pos.mpr hn))
    · intro h; exact mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)
