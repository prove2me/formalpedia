-- Prove2me | solution 1 for QVolTransducer.Supplement.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:02:20.334488+00:00
-- url     : https://prove2.me/submissions/61f81df6-8ffa-4e84-b858-a678a0fe5a48

import Mathlib
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_63.hex_b0.Def_QVolTransducer_ampState
import Definitions.hex_eb.hex_ad.Def_QVolTransducer_Supplement_IsBiAdvSolution

set_option autoImplicit false

open QVolTransducer QVolTransducer.Supplement
open QAlgorithms


namespace T33Aux

lemma advForm_smul_left {H W : Type*} [Fintype H] [DecidableEq H] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (O O' : Matrix H H ℂ) (c : ℂ) (v w : TensorW H W) :
    advForm O O' (c • v) w = (starRingEnd ℂ) c * advForm O O' v w := by
  simp only [advForm, PiLp.smul_apply, inner_smul_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro h' _
  ring

lemma advForm_smul_right {H W : Type*} [Fintype H] [DecidableEq H] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (O O' : Matrix H H ℂ) (c : ℂ) (v w : TensorW H W) :
    advForm O O' v (c • w) = c * advForm O O' v w := by
  simp only [advForm, PiLp.smul_apply, inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro h' _
  ring

lemma advForm_zero_left {H W : Type*} [Fintype H] [DecidableEq H] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (O O' : Matrix H H ℂ) (w : TensorW H W) :
    advForm O O' 0 w = 0 := by
  simp [advForm]

lemma advForm_zero_right {H W : Type*} [Fintype H] [DecidableEq H] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (O O' : Matrix H H ℂ) (v : TensorW H W) :
    advForm O O' v 0 = 0 := by
  simp [advForm]

lemma inner_tensorVec_ket {S : Type*} [Fintype S] (a b : EuclideanSpace ℂ S) (i j : Fin 2) :
    inner ℂ (tensorVec a (ket i)) (tensorVec b (ket j)) = if i = j then inner ℂ a b else 0 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tensorVec, ket, PiLp.toLp_apply, EuclideanSpace.single_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

end T33Aux

theorem solution {S Q W D : Type} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (O : D → Matrix.unitaryGroup Q ℂ) (ψ0 ψ1 ψt0 ψh1 : D → EuclideanSpace ℂ S)
    (hnorm : ∀ x, ‖ψ0 x‖ ^ 2 + ‖ψ1 x‖ ^ 2 = 1) (h0 : ∀ x, 0 < ‖ψ0 x‖) (h1 : ∀ x, 0 < ‖ψ1 x‖)
    (hperp : ∀ x, inner ℂ (ψh1 x) (ψ1 x) = 0)
    (vp vm : D × Fin 4 → TensorW Q W)
    (hv : IsBiAdvSolution
      (fun p : D × Fin 4 => ![ampState (ψ0 p.1) (ψ1 p.1), ampPerp (ψ0 p.1) (ψ1 p.1),
        tensorVec (ψt0 p.1) (ket (0 : Fin 2)), tensorVec (ψh1 p.1) (ket (1 : Fin 2))] p.2)
      (fun p : D × Fin 4 => ![ampState (ψ0 p.1) (ψ1 p.1), -ampPerp (ψ0 p.1) (ψ1 p.1),
        -tensorVec (ψt0 p.1) (ket (0 : Fin 2)), -tensorVec (ψh1 p.1) (ket (1 : Fin 2))] p.2)
      (fun p => (O p.1 : Matrix Q Q ℂ)) vp vm) :
    ∃ wp wm : D × Fin 4 → TensorW Q W,
      IsBiAdvSolution
        (fun p : D × Fin 4 =>
          ![(((Real.sqrt (1 - ‖ψ1 p.1‖ ^ 2) : ℝ) : ℂ))⁻¹ • tensorVec (ψ0 p.1) (ket (0 : Fin 2)),
            (((‖ψ1 p.1‖ : ℝ) : ℂ))⁻¹ • tensorVec (ψ1 p.1) (ket (1 : Fin 2)),
            tensorVec (ψt0 p.1) (ket (0 : Fin 2)), tensorVec (ψh1 p.1) (ket (1 : Fin 2))] p.2)
        (fun p : D × Fin 4 =>
          ![-((((Real.sqrt (1 - ‖ψ1 p.1‖ ^ 2) : ℝ) : ℂ))⁻¹ •
                tensorVec (ψ0 p.1) (ket (0 : Fin 2))),
            (((‖ψ1 p.1‖ : ℝ) : ℂ))⁻¹ • tensorVec (ψ1 p.1) (ket (1 : Fin 2)),
            -tensorVec (ψt0 p.1) (ket (0 : Fin 2)), -tensorVec (ψh1 p.1) (ket (1 : Fin 2))] p.2)
        (fun p => (O p.1 : Matrix Q Q ℂ)) wp wm ∧
      ∀ x, ∀ s : Bool,
        ‖(if s then wp else wm) (x, 0)‖ ^ 2 = 0 ∧
        ‖(if s then wp else wm) (x, 1)‖ ^ 2 = ‖(if s then vp else vm) (x, 0)‖ ^ 2 / ‖ψ1 x‖ ^ 2 ∧
        ‖(if s then wp else wm) (x, 2)‖ ^ 2 = 0 ∧
        ‖(if s then wp else wm) (x, 3)‖ ^ 2 = ‖(if s then vp else vm) (x, 3)‖ ^ 2 := by

  refine ⟨fun p => ![0, (((‖ψ1 p.1‖ : ℝ) : ℂ))⁻¹ • vp (p.1, 0), 0, vp (p.1, 3)] p.2,
          fun p => ![0, (((‖ψ1 p.1‖ : ℝ) : ℂ))⁻¹ • vm (p.1, 0), 0, vm (p.1, 3)] p.2, ?_, ?_⟩
  · intro p q
    obtain ⟨x, i⟩ := p
    obtain ⟨y, j⟩ := q
    have h00 := hv (x, 0) (y, 0)
    have h03 := hv (x, 0) (y, 3)
    have h30 := hv (x, 3) (y, 0)
    have h33 := hv (x, 3) (y, 3)
    simp [inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right, inner_add_left,
      inner_add_right, T33Aux.inner_tensorVec_ket, ampState] at h00 h03 h30 h33
    fin_cases i <;> fin_cases j <;>
      simp [T33Aux.advForm_smul_left, T33Aux.advForm_smul_right, T33Aux.advForm_zero_left, T33Aux.advForm_zero_right,
        inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right, inner_add_left,
        inner_add_right, T33Aux.inner_tensorVec_ket, ampState, h00, h03, h30, h33] <;> ring
  · intro x s
    cases s <;> simp [norm_smul] <;> field_simp
