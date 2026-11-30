-- Prove2me | solution 1 for NullConeClock.orthonormal_cell_form_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:35:32.130478+00:00
-- url     : https://prove2.me/submissions/de3345d7-4c9a-451a-bab5-4339531e8dfe

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Theorems.hex_c6.hex_e6.Thm_NullConeClock_regular_weyl_pair_zero_point

open Real Finset

-- BEGIN SOLUTION HELPERS
private theorem normalize_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (h : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

private theorem pair_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hx : 0 < ‖x‖) (hd : 0 < ‖x‖^2*‖y‖^2-(inner ℝ x y)^2) :
    let c := inner ℝ x y / ‖x‖^2
    let w := y-c • x
    inner ℝ x w = 0 ∧ 0 < ‖w‖ ∧ sqrt (‖x‖^2*‖y‖^2-(inner ℝ x y)^2) = ‖x‖*‖w‖ := by
  intro c w
  have hxy : inner ℝ y x = inner ℝ x y := real_inner_comm x y
  have orth : inner ℝ x w = 0 := by
    simp only [w,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,c]
    field_simp [hx.ne']
    <;> ring
  have eqn : (‖x‖*‖w‖)^2 = ‖x‖^2*‖y‖^2-(inner ℝ x y)^2 := by
    rw [mul_pow,show ‖w‖^2 = _ from norm_sub_sq_real y (c • x)]
    rw [real_inner_smul_right,hxy,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    dsimp [c]
    field_simp [hx.ne']
    <;> ring
  have hw : 0 < ‖w‖ := by
    by_contra! h
    have z : ‖w‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [z,mul_zero,zero_pow (by decide : 2 ≠ 0)] at eqn
    linarith
  exact ⟨orth,hw,by rw [←eqn,Real.sqrt_sq (mul_nonneg hx.le hw.le)]⟩

theorem solution {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {N : ℕ}
    (x y : Fin N → E) (T : E → H) (Tsub : ∀ u v, T (u-v) = T u-T v)
    (Tsmul : ∀ (r : ℝ) u, T (r • u) = (r : ℂ) • T u)
    (ψ : H) (ℏ Q : ℝ) (hℏ : 0 ≤ ℏ) (br : Fin N → ℝ)
    (hx : ∀ i, 0 < ‖x i‖) (hD : ∀ i, 0 < ‖x i‖^2*‖y i‖^2-(inner ℝ (x i) (y i))^2)
    (disjoint_cells : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = 0 ∧ inner ℝ (x i) (y j) = 0 ∧
        inner ℝ (y i) (x j) = 0 ∧ inner ℝ (y i) (y j) = 0)
    (comm : ∀ i, 2*(inner ℂ (T (x i)) (T (y i))).im = ℏ * br i * ‖ψ‖^2)
    (form : ∀ z : Fin N × Bool → E, Orthonormal ℝ z →
        (∑ i : Fin N, (‖T (z (i,false))‖^2 + ‖T (z (i,true))‖^2)/4) ≤ Q) :
    ‖ψ‖^2 * (∑ i : Fin N, ℏ*|br i|/(4*Real.sqrt (‖x i‖^2*‖y i‖^2-(inner ℝ (x i) (y i))^2))) ≤ Q := by
  let c := fun i => inner ℝ (x i) (y i) / ‖x i‖^2
  let w := fun i => y i - c i • x i
  let D := fun i => ‖x i‖^2*‖y i‖^2-(inner ℝ (x i) (y i))^2
  let e := fun i => ‖x i‖⁻¹ • x i
  let f := fun i => ‖w i‖⁻¹ • w i
  let z := fun p : Fin N × Bool => if p.2 then f p.1 else e p.1
  have pair (i) : inner ℝ (x i) (w i) = 0 ∧ 0 < ‖w i‖ ∧ sqrt (D i) = ‖x i‖*‖w i‖ :=
    pair_residual _ _ (hx i) (hD i)
  have ortho : Orthonormal ℝ z := by
    constructor
    · rintro ⟨i,t⟩
      cases t
      · exact normalize_norm _ (hx i)
      · exact normalize_norm _ (pair i).2.1
    · rintro ⟨i,s⟩ ⟨j,t⟩ h
      by_cases ij : i = j
      · subst j
        have hw := (pair i).1
        have hw' : inner ℝ (w i) (x i) = 0 := (real_inner_comm (x i) (w i)).trans hw
        cases s <;> cases t <;> simp_all [z,e,f,real_inner_smul_left,real_inner_smul_right]
      · obtain ⟨hxx,hxy,hyx,hyy⟩ := disjoint_cells i j ij
        cases s <;> cases t <;> simp [z,e,f,w,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hxx,hxy,hyx,hyy]
  have cell (i) : ‖ψ‖^2 * (ℏ*|br i|/(4*sqrt (D i))) ≤ (‖T (e i)‖^2 + ‖T (f i)‖^2)/4 := by
    have im_eq : (inner ℂ (T (e i)) (T (f i))).im =
        (‖x i‖⁻¹*‖w i‖⁻¹)*(inner ℂ (T (x i)) (T (y i))).im := by
      simp only [e,f,Tsmul,show T (w i) = T (y i) - ((c i : ℝ):ℂ) • T (x i) by simp [w,Tsub,Tsmul],
            inner_smul_left,inner_smul_right,inner_sub_right,inner_self_eq_norm_sq_to_K]
      simp [pow_two,Complex.mul_im]
      <;> ring
    have hcomm : 2*(inner ℂ (T (e i)) (T (f i))).im = ℏ*(br i / sqrt (D i))*‖ψ‖^2 := by
      rw [im_eq,(pair i).2.2]
      calc
        _ = (‖x i‖⁻¹*‖w i‖⁻¹) * (2*(inner ℂ (T (x i)) (T (y i))).im) := by ring
        _ = _ := by rw [comm i]; ring
    have h := NullConeClock.regular_weyl_pair_zero_point ψ (T (e i)) (T (f i)) 1 0 1 ℏ
      (br i / sqrt (D i)) zero_lt_one (by norm_num) hℏ hcomm
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)] at h
    norm_num at h
    convert h using 1 <;> ring
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ => cell i)).trans (form z ortho)
