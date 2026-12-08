-- Prove2me | solution 1 for HKOT23.FiniteSampler.su2_diagonal_rotation_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:22:36.504502+00:00
-- url     : https://prove2.me/submissions/91ab6e82-e7ec-43dc-bcc3-4574b319da20

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix Complex
open scoped ComplexConjugate

private theorem su2_entries (U : specialUnitaryGroup (Fin 2) ℂ) :
    let A := U.val
    A 1 1 = conj (A 0 0) ∧ A 1 0 = -conj (A 0 1) ∧ ‖A 0 0‖^2+‖A 0 1‖^2=1 := by
  intro A
  obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp U.property
  have H : A * A.conjTranspose = 1 := mem_unitaryGroup_iff.mp hu
  have H' : A.adjugate * A = 1 := by
    rw [adjugate_mul,hd,one_smul]
  have Adj : A.conjTranspose = A.adjugate := by
    calc
      _ = 1*A.conjTranspose := (one_mul _).symm
      _ = (A.adjugate*A)*A.conjTranspose := by rw [H']
      _ = A.adjugate := by rw [mul_assoc,H,mul_one]
  rw [adjugate_fin_two] at Adj
  have d₁ := congrFun (congrFun Adj (0 : Fin 2)) (0 : Fin 2)
  have d₂ := congrFun (congrFun Adj (1 : Fin 2)) (0 : Fin 2)
  simp at d₁ d₂
  have HH := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) H
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, star_def,
    Matrix.one_apply_eq, Complex.add_re, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, Complex.one_re] at HH
  exact ⟨d₁.symm, by rw [d₂,neg_neg],HH⟩

private theorem exp_join (s t : ℝ) :
    Complex.exp ((s:ℂ)*I)*Complex.exp ((t:ℂ)*I)=Complex.exp (((s+t:ℝ):ℂ)*I) := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem solution (U : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β θ : ℝ,
      U.val =
        (!![Complex.exp ((α:ℂ)*I), 0; 0, Complex.exp ((-α:ℝ)*I)] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)] *
        !![Complex.exp ((β:ℂ)*I), 0; 0, Complex.exp ((-β:ℝ)*I)] := by
  obtain ⟨h11,h10,hnorm⟩ := su2_entries U
  let a := U.val 0 0
  let b := U.val 0 1
  let α := (a.arg+b.arg)/2
  let β := (a.arg-b.arg)/2
  let θ := Real.arccos ‖a‖
  have hc : Real.cos θ = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) (by
    change ‖a‖^2+‖b‖^2=1 at hnorm
    nlinarith [norm_nonneg a, sq_nonneg ‖b‖])
  have hs : Real.sin θ = ‖b‖ := by
    have H := Real.sin_sq_add_cos_sq θ
    rw [hc] at H
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg ‖a‖) (Real.arccos_le_pi ‖a‖)
    change ‖a‖^2+‖b‖^2=1 at hnorm
    nlinarith [norm_nonneg b]
  have hαβ : α + β = a.arg := by dsimp [α,β]; ring
  have hαβ' : α + -β = b.arg := by dsimp [α,β]; ring
  have hα'β : -α + β = -b.arg := by linarith
  have hα'β' : -α + -β = -a.arg := by linarith
  have hconj (z : ℂ) : (‖z‖ : ℂ) * Complex.exp ((-z.arg:ℝ)*I) = conj z := by
    have H := congrArg conj (Complex.norm_mul_exp_arg_mul_I z)
    rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      ← neg_mul_eq_mul_neg] at H
    simpa only [Complex.ofReal_neg,neg_mul] using H
  refine ⟨α,β,θ,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,hc,hs]
  · rw [mul_comm (Complex.exp ((α:ℂ)*I)),mul_assoc,exp_join,hαβ]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · rw [← neg_mul,← Complex.ofReal_neg,mul_comm (Complex.exp ((α:ℂ)*I)),mul_assoc,exp_join,hαβ']
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · have H : Complex.exp ((-α:ℝ)*I) * (‖b‖:ℂ) * Complex.exp ((β:ℂ)*I) = conj b := by
      rw [mul_comm (Complex.exp ((-α:ℝ)*I)),mul_assoc,exp_join,hα'β,hconj]
    simpa only [Complex.ofReal_neg,neg_mul] using h10.trans (congrArg Neg.neg H.symm)
  · simp only [← neg_mul, ← Complex.ofReal_neg]
    rw [mul_comm (Complex.exp ((-α:ℝ)*I)),mul_assoc,exp_join,hα'β',hconj]
    exact h11
