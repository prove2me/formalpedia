-- Prove2me | solution 1 for Arxiv2003_13288.keller_transverse_on_shell
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T20:56:30.66548+00:00
-- url     : https://prove2.me/submissions/bb8623c8-e813-4e3f-81c8-536722d7b295

import Mathlib
import Definitions.hex_76.hex_67.Def_Arxiv2003_13288_Basic

open MeasureTheory Filter Topology
open Arxiv2003_13288

namespace SolKeller

/-! ### 1. Spherical coordinates change of variables on `E3` -/

private noncomputable def sphFun (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * Real.sin (x 1) * Real.cos (x 2),
    x 0 * Real.sin (x 1) * Real.sin (x 2),
    x 0 * Real.cos (x 1)]

private noncomputable def sphBox (ε : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ε < x 0 ∧ 0 < x 1 ∧ x 1 < Real.pi ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi}

private lemma measurableSet_sphBox (ε : ℝ) : MeasurableSet (sphBox ε) := by
  have h0 : Measurable (fun x : Fin 3 → ℝ => x 0) := measurable_pi_apply 0
  have h1 : Measurable (fun x : Fin 3 → ℝ => x 1) := measurable_pi_apply 1
  have h2 : Measurable (fun x : Fin 3 → ℝ => x 2) := measurable_pi_apply 2
  exact (measurableSet_lt measurable_const h0).inter <|
    (measurableSet_lt measurable_const h1).inter <|
    (measurableSet_lt h1 measurable_const).inter <|
    (measurableSet_lt measurable_const h2).inter
    (measurableSet_lt h2 measurable_const)

private lemma norm_toLp_sphFun (x : Fin 3 → ℝ) (hx0 : 0 ≤ x 0) :
    ‖WithLp.toLp 2 (sphFun x)‖ = x 0 := by
  have hsq : ‖WithLp.toLp 2 (sphFun x)‖ ^ 2 = (x 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, sphFun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    have h1 := Real.sin_sq_add_cos_sq (x 1)
    have h2 := Real.sin_sq_add_cos_sq (x 2)
    nlinarith [sq_nonneg (x 0 * Real.sin (x 1)), sq_nonneg (x 0)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (sphFun x))]

private noncomputable def sphJac (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.sin (x 1) * Real.cos (x 2), x 0 * Real.cos (x 1) * Real.cos (x 2),
      -(x 0 * Real.sin (x 1) * Real.sin (x 2))],
    ![Real.sin (x 1) * Real.sin (x 2), x 0 * Real.cos (x 1) * Real.sin (x 2),
      x 0 * Real.sin (x 1) * Real.cos (x 2)],
    ![Real.cos (x 1), -(x 0 * Real.sin (x 1)), 0]]

private lemma hasFDerivAt_sphFun (x : Fin 3 → ℝ) :
    HasFDerivAt sphFun (Matrix.toLin' (sphJac x)).toContinuousLinearMap x := by
  have hp0 : HasFDerivAt (fun v : Fin 3 → ℝ => v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Fin 3 → ℝ => v 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun v : Fin 3 → ℝ => v 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  have hs1 : HasFDerivAt (fun v : Fin 3 → ℝ => Real.sin (v 1))
      (Real.cos (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x hp1
  have hc1 : HasFDerivAt (fun v : Fin 3 → ℝ => Real.cos (v 1))
      (-(Real.sin (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x hp1
  have hs2 : HasFDerivAt (fun v : Fin 3 → ℝ => Real.sin (v 2))
      (Real.cos (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x hp2
  have hc2 : HasFDerivAt (fun v : Fin 3 → ℝ => Real.cos (v 2))
      (-(Real.sin (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x hp2
  have hd0 := (hp0.mul hs1).mul hc2
  have hd1 := (hp0.mul hs1).mul hs2
  have hd2 := hp0.mul hc1
  let d0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (x 0 * Real.sin (x 1)) • (-(Real.sin (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) +
      Real.cos (x 2) • (x 0 • (Real.cos (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
        Real.sin (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  let d1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (x 0 * Real.sin (x 1)) • (Real.cos (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) +
      Real.sin (x 2) • (x 0 • (Real.cos (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
        Real.sin (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  let d2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    x 0 • (-(Real.sin (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) +
      Real.cos (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  have heq : (Matrix.toLin' (sphJac x)).toContinuousLinearMap =
      ContinuousLinearMap.pi ![d0, d1, d2] := by
    ext v i
    fin_cases i
    · change (sphJac x).mulVec v 0 = d0 v
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphJac,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d0,
        FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg,
        Pi.add_apply, Pi.smul_apply, Pi.neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    · change (sphJac x).mulVec v 1 = d1 v
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphJac,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d1,
        FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    · change (sphJac x).mulVec v 2 = d2 v
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphJac,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d2,
        FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg,
        Pi.add_apply, Pi.smul_apply, Pi.neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
  rw [heq, hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

private lemma det_sphJac (x : Fin 3 → ℝ) :
    (Matrix.toLin' (sphJac x)).toContinuousLinearMap.det = (x 0) ^ 2 * Real.sin (x 1) := by
  change (Matrix.toLin' (sphJac x)).det = _
  rw [LinearMap.det_toLin', Matrix.det_fin_three]
  simp only [sphJac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.sin_sq_add_cos_sq (x 1)
  have h2 := Real.sin_sq_add_cos_sq (x 2)
  calc
    _ = (x 0) ^ 2 * Real.sin (x 1) *
          (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2) *
          (Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2) := by ring
    _ = (x 0) ^ 2 * Real.sin (x 1) := by rw [h1, h2, mul_one, mul_one]

private lemma injOn_sphFun (ε : ℝ) (hε : 0 ≤ ε) : Set.InjOn sphFun (sphBox ε) := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, hx1_pos, hx1_lt, hx2_pos, hx2_lt⟩
  rcases hy with ⟨hy0, hy1_pos, hy1_lt, hy2_pos, hy2_lt⟩
  have hx0_pos : 0 < x 0 := lt_of_le_of_lt hε hx0
  have hy0_pos : 0 < y 0 := lt_of_le_of_lt hε hy0
  have h0 : x 0 = y 0 := by
    have hnx := norm_toLp_sphFun x hx0_pos.le
    have hny := norm_toLp_sphFun y hy0_pos.le
    rw [hxy] at hnx
    linarith
  have h2val : x 0 * Real.cos (x 1) = y 0 * Real.cos (y 1) := by
    simpa [sphFun] using congr_fun hxy 2
  have hcos1 : Real.cos (x 1) = Real.cos (y 1) := by
    rw [h0] at h2val
    exact mul_left_cancel₀ hy0_pos.ne' h2val
  have h1 : x 1 = y 1 := Real.injOn_cos ⟨hx1_pos.le, hx1_lt.le⟩ ⟨hy1_pos.le, hy1_lt.le⟩ hcos1
  have hs1_pos : 0 < Real.sin (x 1) := Real.sin_pos_of_pos_of_lt_pi hx1_pos hx1_lt
  have h0val : x 0 * Real.sin (x 1) * Real.cos (x 2) = y 0 * Real.sin (y 1) * Real.cos (y 2) := by
    simpa [sphFun] using congr_fun hxy 0
  have h1val : x 0 * Real.sin (x 1) * Real.sin (x 2) = y 0 * Real.sin (y 1) * Real.sin (y 2) := by
    simpa [sphFun] using congr_fun hxy 1
  have hmul_ne : x 0 * Real.sin (x 1) ≠ 0 := mul_ne_zero hx0_pos.ne' hs1_pos.ne'
  rw [← h0, ← h1] at h0val h1val
  have hcos2 : Real.cos (x 2) = Real.cos (y 2) := mul_left_cancel₀ hmul_ne h0val
  have hsin2 : Real.sin (x 2) = Real.sin (y 2) := mul_left_cancel₀ hmul_ne h1val
  have hexp : Complex.exp ((x 2 : ℂ) * Complex.I) = Complex.exp ((y 2 : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos2, hsin2]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨n, hn⟩
  have hdiff : x 2 = y 2 + (n : ℝ) * (2 * Real.pi) := by
    have hIm := congr_arg Complex.im hn
    simp at hIm
    linarith
  have hn0 : n = 0 := by
    by_contra hne
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  have h2 : x 2 = y 2 := by rw [hn0] at hdiff; simp at hdiff; exact hdiff
  ext i
  fin_cases i <;> assumption

private lemma sphFun_image_ae_eq (ε : ℝ) (hε : 0 ≤ ε) :
    sphFun '' sphBox ε =ᵐ[volume] {v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖} := by
  have hsub : sphFun '' sphBox ε ⊆ {v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖} := by
    rintro v ⟨x, hx, rfl⟩
    change ε < ‖WithLp.toLp 2 (sphFun x)‖
    rw [norm_toLp_sphFun x (le_trans hε hx.1.le)]
    exact hx.1
  have hdiff : {v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖} \ (sphFun '' sphBox ε) ⊆
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) : Set (Fin 3 → ℝ)) := by
    intro v ⟨hv_norm, hv_not⟩
    change v 1 = 0
    by_contra hv1
    apply hv_not
    set r : ℝ := ‖WithLp.toLp 2 v‖ with hr_def
    have hr_gt : ε < r := hv_norm
    have hr_pos : 0 < r := lt_of_le_of_lt hε hr_gt
    have hr_sq : r ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      rw [hr_def, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    have hv1_sq : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hv1
    have hv2_lt : |v 2| < r := by
      have : (v 2) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (v 0)]
      rw [← sq_abs (v 2), ← sq_abs r, abs_of_pos hr_pos] at this
      nlinarith [abs_nonneg (v 2)]
    have hratio_gt : -1 < v 2 / r := by
      rw [lt_div_iff₀ hr_pos]; linarith [(abs_lt.mp hv2_lt).1]
    have hratio_lt : v 2 / r < 1 := by
      rw [div_lt_iff₀ hr_pos]; linarith [(abs_lt.mp hv2_lt).2]
    set θ : ℝ := Real.arccos (v 2 / r)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hratio_lt
    have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hratio_gt
    have hcosθ : Real.cos θ = v 2 / r := Real.cos_arccos hratio_gt.le hratio_lt.le
    have hsinθ_sq : (r * Real.sin θ) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hcosθ] at this
      have hsin2 : Real.sin θ ^ 2 = 1 - (v 2 / r) ^ 2 := by linarith
      calc (r * Real.sin θ) ^ 2 = r ^ 2 * Real.sin θ ^ 2 := by ring
        _ = r ^ 2 * (1 - (v 2 / r) ^ 2) := by rw [hsin2]
        _ = r ^ 2 - (v 2) ^ 2 := by field_simp [hr_pos.ne']
        _ = (v 0) ^ 2 + (v 1) ^ 2 := by linarith
    have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    set z : ℂ := ⟨v 0, v 1⟩
    have hz_norm : ‖z‖ = r * Real.sin θ := by
      have hz_sq : ‖z‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [z]; ring
      nlinarith [norm_nonneg z, mul_pos hr_pos hsinθ_pos]
    have hz_ne : z ≠ 0 := by
      intro hz0
      have : z.im = 0 := by rw [hz0]; rfl
      exact hv1 this
    have hsin_arg : Real.sin z.arg = v 1 / (r * Real.sin θ) := by
      rw [Complex.sin_arg, hz_norm]
    have hcos_arg : Real.cos z.arg = v 0 / (r * Real.sin θ) := by
      rw [Complex.cos_arg hz_ne, hz_norm]
    have harg_mem := Complex.arg_mem_Ioc z
    set φ : ℝ := if 0 < v 1 then z.arg else z.arg + 2 * Real.pi
    have hφ_pos : 0 < φ := by
      by_cases h : 0 < v 1
      · simp only [φ, h, ↓reduceIte]
        have hsp : 0 < Real.sin z.arg := by
          rw [hsin_arg]; exact div_pos h (mul_pos hr_pos hsinθ_pos)
        by_contra hle
        push Not at hle
        have hsn : 0 ≤ Real.sin (-z.arg) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [harg_mem.1])
        rw [Real.sin_neg] at hsn
        linarith
      · simp only [φ, h, ↓reduceIte]
        linarith [harg_mem.1, Real.pi_pos]
    have hφ_lt : φ < 2 * Real.pi := by
      by_cases h : 0 < v 1
      · simp only [φ, h, ↓reduceIte]
        linarith [harg_mem.2, Real.pi_pos]
      · simp only [φ, h, ↓reduceIte]
        have hv1_neg : v 1 < 0 := lt_of_le_of_ne (le_of_not_gt h) hv1
        have hsn : Real.sin z.arg < 0 := by
          rw [hsin_arg]; exact div_neg_of_neg_of_pos hv1_neg (mul_pos hr_pos hsinθ_pos)
        have harg_neg : z.arg < 0 := by
          by_contra hge
          push Not at hge
          have hsp : 0 ≤ Real.sin z.arg := Real.sin_nonneg_of_nonneg_of_le_pi hge harg_mem.2
          linarith
        linarith
    have hcosφ : Real.cos φ = v 0 / (r * Real.sin θ) := by
      by_cases h : 0 < v 1
      · simp only [φ, h, ↓reduceIte]; exact hcos_arg
      · simp only [φ, h, ↓reduceIte, Real.cos_add_two_pi]; exact hcos_arg
    have hsinφ : Real.sin φ = v 1 / (r * Real.sin θ) := by
      by_cases h : 0 < v 1
      · simp only [φ, h, ↓reduceIte]; exact hsin_arg
      · simp only [φ, h, ↓reduceIte, Real.sin_add_two_pi]; exact hsin_arg
    refine ⟨![r, θ, φ], ⟨hr_gt, hθ_pos, hθ_lt, hφ_pos, hφ_lt⟩, ?_⟩
    have hrs_ne : r * Real.sin θ ≠ 0 := (mul_pos hr_pos hsinθ_pos).ne'
    ext i
    fin_cases i
    · change r * Real.sin θ * Real.cos φ = v 0
      rw [hcosφ]; field_simp [hrs_ne]
    · change r * Real.sin θ * Real.sin φ = v 1
      rw [hsinφ]; field_simp [hrs_ne]
    · change r * Real.cos θ = v 2
      rw [hcosθ]; field_simp [hr_pos.ne']
  have hker_ne_top : LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) ≠ ⊤ := by
    intro htop
    have hmem : (![0, 1, 0] : Fin 3 → ℝ) ∈
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) := by
      rw [htop]; trivial
    simp at hmem
  have hker_zero :
      volume (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) :
        Set (Fin 3 → ℝ)) = 0 :=
    Measure.addHaar_submodule volume _ hker_ne_top
  have hmeas_zero : volume ({v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖} \ (sphFun '' sphBox ε)) = 0 :=
    measure_mono_null hdiff hker_zero
  rw [MeasureTheory.ae_eq_set]
  exact ⟨by simp [Set.sdiff_eq_empty.mpr hsub], hmeas_zero⟩

private noncomputable def tripleEquiv : (ℝ × (ℝ × ℝ)) ≃ᵐ (Fin 3 → ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm

private lemma tripleEquiv_apply (p : ℝ × (ℝ × ℝ)) :
    tripleEquiv p = ![p.1, p.2.1, p.2.2] := by
  ext i
  fin_cases i <;> rfl

private lemma measurePreserving_tripleEquiv :
    MeasurePreserving tripleEquiv volume volume := by
  unfold tripleEquiv
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).comp
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)

private lemma tripleEquiv_preimage_sphBox (ε : ℝ) :
    tripleEquiv ⁻¹' sphBox ε =
      Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) := by
  ext ⟨r, θ, φ⟩
  simp only [Set.mem_preimage, tripleEquiv_apply, sphBox, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo]
  tauto

private lemma setIntegral_exterior_eq_spherical {ε : ℝ} (hε : 0 ≤ ε) (f : E3 → ℂ)
    (hint : IntegrableOn
      (fun p : ℝ × (ℝ × ℝ) =>
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])))
      (Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)))) :
    ∫ y in {y : E3 | ε < ‖y‖}, f y =
      ∫ r in Set.Ioi ε, ∫ θ in Set.Ioo 0 Real.pi, ∫ φ in Set.Ioo 0 (2 * Real.pi),
        ((r ^ 2 * Real.sin θ : ℝ) : ℂ) *
          f (WithLp.toLp 2 (sphFun ![r, θ, φ])) := by
  have h1 : ∫ y in {y : E3 | ε < ‖y‖}, f y =
      ∫ v in {v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖}, f (WithLp.toLp 2 v) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 3)
    simpa [Set.preimage] using
      (hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
        f {y : E3 | ε < ‖y‖}).symm
  rw [h1, ← setIntegral_congr_set (sphFun_image_ae_eq ε hε)]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_sphBox ε)
    (fun x _ => (hasFDerivAt_sphFun x).hasFDerivWithinAt) (injOn_sphFun ε hε)]
  have hcongr : ∫ x in sphBox ε,
      |(Matrix.toLin' (sphJac x)).toContinuousLinearMap.det| • f (WithLp.toLp 2 (sphFun x)) =
      ∫ x in sphBox ε, ((x 0 ^ 2 * Real.sin (x 1) : ℝ) : ℂ) * f (WithLp.toLp 2 (sphFun x)) := by
    refine setIntegral_congr_fun (measurableSet_sphBox ε) (fun x hx => ?_)
    rw [det_sphJac, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2.1).le), Complex.real_smul]
  rw [hcongr]
  have h2 : ∫ x in sphBox ε, ((x 0 ^ 2 * Real.sin (x 1) : ℝ) : ℂ) * f (WithLp.toLp 2 (sphFun x)) =
      ∫ p in tripleEquiv ⁻¹' sphBox ε,
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])) := by
    have h := (measurePreserving_tripleEquiv.setIntegral_preimage_emb
      tripleEquiv.measurableEmbedding
      (fun x => ((x 0 ^ 2 * Real.sin (x 1) : ℝ) : ℂ) * f (WithLp.toLp 2 (sphFun x)))
      (sphBox ε)).symm
    simpa [tripleEquiv_apply] using h
  rw [h2, tripleEquiv_preimage_sphBox ε]
  have hint' : IntegrableOn
      (fun p : ℝ × (ℝ × ℝ) =>
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])))
      (Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)))
      (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hint
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint']
  have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioi ε)),
      IntegrableOn
        (fun q : ℝ × ℝ =>
          ((r ^ 2 * Real.sin q.1 : ℝ) : ℂ) * f (WithLp.toLp 2 (sphFun ![r, q.1, q.2])))
        (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) (volume.prod volume) := by
    have hprod := hint'.integrable
    rw [← Measure.prod_restrict] at hprod
    exact hprod.prod_right_ae.mono fun r hr => by
      simpa [IntegrableOn, Measure.volume_eq_prod] using hr
  refine integral_congr_ae (hae.mono fun r hr => ?_)
  dsimp only
  rw [Measure.volume_eq_prod, setIntegral_prod _ hr]

/-! ### 2. Orthonormal frame rotation for `(e, u × e, u)` -/

private noncomputable def crossE3 (u e : E3) : E3 :=
  WithLp.toLp 2 ![u 1 * e 2 - u 2 * e 1, u 2 * e 0 - u 0 * e 2, u 0 * e 1 - u 1 * e 0]

private lemma inner_eq_sum (x y : E3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

private lemma norm_sq_eq_sum (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

private lemma frame_orthonormal (u e : E3) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hue : inner ℝ u e = 0) :
    ‖crossE3 u e‖ = 1 ∧ inner ℝ u (crossE3 u e) = 0 ∧ inner ℝ e (crossE3 u e) = 0 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := norm_sq_eq_sum u; rw [hu] at this; linarith
  have he2 : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    have := norm_sq_eq_sum e; rw [he] at this; linarith
  have hue' : u 0 * e 0 + u 1 * e 1 + u 2 * e 2 = 0 := by
    rwa [inner_eq_sum] at hue
  refine ⟨?_, ?_, ?_⟩
  · have hw2 : ‖crossE3 u e‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum]
      simp only [crossE3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hid : (u 1 * e 2 - u 2 * e 1) ^ 2 + (u 2 * e 0 - u 0 * e 2) ^ 2 +
          (u 0 * e 1 - u 1 * e 0) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) -
          (u 0 * e 0 + u 1 * e 1 + u 2 * e 2) ^ 2 := by ring
      rw [hid, hu2, he2, hue']; norm_num
    nlinarith [norm_nonneg (crossE3 u e)]
  · rw [inner_eq_sum]
    simp only [crossE3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [inner_eq_sum]
    simp only [crossE3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private noncomputable def frameIso (u e : E3) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hue : inner ℝ u e = 0) : E3 ≃ₗᵢ[ℝ] E3 :=
  let w := crossE3 u e
  let f : E3 →ₗ[ℝ] E3 :=
    { toFun := fun x => x 0 • e + x 1 • w + x 2 • u
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  let g : E3 →ₗ[ℝ] E3 :=
    { toFun := fun y => WithLp.toLp 2 ![inner ℝ e y, inner ℝ w y, inner ℝ u y]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [inner_smul_right] }
  have hfr : ‖w‖ = 1 ∧ inner ℝ u w = 0 ∧ inner ℝ e w = 0 := frame_orthonormal u e hu he hue
  have hw : ‖w‖ = 1 := hfr.1
  have huw : inner ℝ u w = 0 := hfr.2.1
  have hew : inner ℝ e w = 0 := hfr.2.2
  have heu : inner ℝ e u = 0 := by rw [real_inner_comm]; exact hue
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hgf : g.comp f = LinearMap.id := by
    ext x i
    fin_cases i
    · change inner ℝ e (x 0 • e + x 1 • w + x 2 • u) = x 0
      simp [inner_add_right, inner_smul_right, he, hew, heu]
    · change inner ℝ w (x 0 • e + x 1 • w + x 2 • u) = x 1
      have hwe : inner ℝ w e = 0 := by rw [real_inner_comm]; exact hew
      simp [inner_add_right, inner_smul_right, hw, hwe, hwu]
    · change inner ℝ u (x 0 • e + x 1 • w + x 2 • u) = x 2
      simp [inner_add_right, inner_smul_right, hu, hue, huw]
  have hfg : f.comp g = LinearMap.id := by
    have hfinj : Function.Injective f := by
      intro x y hxy
      have := congr_arg g hxy
      have hx : g (f x) = x := by simpa using congr_arg (fun L : E3 →ₗ[ℝ] E3 => L x) hgf
      have hy : g (f y) = y := by simpa using congr_arg (fun L : E3 →ₗ[ℝ] E3 => L y) hgf
      rw [hx, hy] at this
      exact this
    have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfinj
    ext y
    rcases hfsurj y with ⟨x, rfl⟩
    have hx : g (f x) = x := by simpa using congr_arg (fun L : E3 →ₗ[ℝ] E3 => L x) hgf
    simp [hx]
  have h_norm : ∀ x : E3, ‖f x‖ = ‖x‖ := by
    intro x
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖x 0 • e + x 1 • w + x 2 • u‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_add_sq_real, norm_add_sq_real]
      simp only [inner_add_left, inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs,
        he, hw, hu, heu, hew, hwu, mul_one, mul_zero, add_zero]
      rw [norm_sq_eq_sum]
      simp [sq_abs]
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  { toLinearEquiv := LinearEquiv.ofLinearMap f g hfg hgf
    norm_map' := h_norm }

private lemma frameIso_apply (u e : E3) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hue : inner ℝ u e = 0) (x : E3) :
    frameIso u e hu he hue x = x 0 • e + x 1 • crossE3 u e + x 2 • u :=
  rfl

private lemma frameIso_inner_e (u e : E3) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hue : inner ℝ u e = 0) (x : E3) :
    inner ℝ e (frameIso u e hu he hue x) = x 0 := by
  have hfr := frame_orthonormal u e hu he hue
  have heu : inner ℝ e u = 0 := by rw [real_inner_comm]; exact hue
  rw [frameIso_apply]
  simp [inner_add_right, inner_smul_right, he, hfr.2.2, heu]

private lemma frameIso_inner_u (u e : E3) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hue : inner ℝ u e = 0) (x : E3) :
    inner ℝ u (frameIso u e hu he hue x) = x 2 := by
  have hfr := frame_orthonormal u e hu he hue
  rw [frameIso_apply]
  simp [inner_add_right, inner_smul_right, hu, hue, hfr.2.1]

/-! ### 3. Quadratic form evaluation and angular integrals -/

private lemma quadForm_greenReg (k : ℝ) (v e : E3) (he : ‖e‖ = 1) :
    quadForm (greenReg k v) e =
      greenPerp k ‖v‖ +
        (greenPar k ‖v‖ - greenPerp k ‖v‖) * ((‖v‖⁻¹ * inner ℝ e v : ℝ) : ℂ) ^ 2 := by
  have h1 : quadForm (1 : Matrix (Fin 3) (Fin 3) ℂ) e = 1 := by
    unfold quadForm
    have he2 : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
      have := norm_sq_eq_sum e; rw [he] at this; linarith
    simp only [Fin.sum_univ_three, Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    have hcast : ((e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 : ℝ) : ℂ) = 1 := by rw [he2]; simp
    push_cast at hcast
    linear_combination hcast
  have hdyad : ∀ w : E3, quadForm (dyad w) e = ((inner ℝ e w : ℝ) : ℂ) ^ 2 := by
    intro w
    unfold quadForm dyad
    rw [inner_eq_sum]
    simp only [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hlin : ∀ (a b : ℂ) (M N : Matrix (Fin 3) (Fin 3) ℂ),
      quadForm (a • M + b • N) e = a * quadForm M e + b * quadForm N e := by
    intro a b M N
    unfold quadForm
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hsub : ∀ (M N : Matrix (Fin 3) (Fin 3) ℂ),
      quadForm (M - N) e = quadForm M e - quadForm N e := by
    intro M N
    unfold quadForm
    simp only [Matrix.sub_apply, Fin.sum_univ_three]
    ring
  unfold greenReg
  rw [hlin, hsub, h1, hdyad, inner_smul_right]
  ring

private lemma integral_Ioo_one_two_pi :
    ∫ _φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (1 : ℂ) = (2 * Real.pi : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simp

private lemma integral_Ioo_cos_sq_two_pi :
    ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), ((Real.cos φ : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hF : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => ((t / 2 + Real.sin (2 * t) / 4 : ℝ) : ℂ))
        (((Real.cos φ : ℝ) : ℂ) ^ 2) φ := by
    intro φ _
    have hd : HasDerivAt (fun t : ℝ => t / 2 + Real.sin (2 * t) / 4) (Real.cos φ ^ 2) φ := by
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) φ := (hasDerivAt_id φ).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4)
          (Real.cos (2 * φ) * 2 / 4) φ := by
        have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 φ := by
          simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
        exact ((Real.hasDerivAt_sin (2 * φ)).comp φ hlin).div_const 4
      have hderiv : 1 / 2 + Real.cos (2 * φ) * 2 / 4 = Real.cos φ ^ 2 := by
        rw [Real.cos_two_mul]; ring
      rw [← hderiv]
      exact h1.add h2
    simpa [Complex.ofReal_pow] using hd.ofReal_comp
  have hint : IntervalIntegrable (fun φ : ℝ => ((Real.cos φ : ℝ) : ℂ) ^ 2) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp Real.continuous_cos).pow 2).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = 4 * Real.pi := by ring
    rw [this]; exact Real.sin_nat_mul_pi 4
  simp [hsin4]

private lemma integral_Ioo_sin_exp (x : ℝ) (hx : x ≠ 0) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
      (Real.sin θ : ℂ) * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ)) =
      2 * (sphJ0 x : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  let F : ℝ → ℂ := fun θ =>
    (Complex.I / (x : ℂ)) * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ))
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F
        ((Real.sin θ : ℂ) * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ))) θ := by
    intro θ _
    have harg : HasDerivAt (fun t : ℝ => Complex.I * ((x * Real.cos t : ℝ) : ℂ))
        (Complex.I * ((x * (-Real.sin θ) : ℝ) : ℂ)) θ := by
      have h1 : HasDerivAt (fun t : ℝ => x * Real.cos t) (x * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul x
      exact h1.ofReal_comp.const_mul Complex.I
    have hexp := harg.cexp
    have hmul := hexp.const_mul (Complex.I / (x : ℂ))
    have hderiv : (Complex.I / (x : ℂ)) *
        (Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ)) *
          (Complex.I * ((x * -Real.sin θ : ℝ) : ℂ))) =
        (Real.sin θ : ℂ) * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (Complex.I / (x : ℂ)) *
            (Complex.exp (Complex.I * ((x : ℂ) * (Real.cos θ : ℂ))) *
              (Complex.I * ((x : ℂ) * -(Real.sin θ : ℂ))))
          = -((Complex.I * Complex.I) * ((x : ℂ) / (x : ℂ))) *
              (Real.sin θ : ℂ) * Complex.exp (Complex.I * ((x : ℂ) * (Real.cos θ : ℂ))) := by ring
        _ = (Real.sin θ : ℂ) * Complex.exp (Complex.I * ((x : ℂ) * (Real.cos θ : ℂ))) := by
              rw [hI2, div_self hxc]; ring
    rw [← hderiv]
    exact hmul
  have hint : IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ : ℂ) * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ)))
      volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    exact (Complex.continuous_ofReal.comp Real.continuous_sin).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, Real.cos_pi, Real.cos_zero, mul_neg_one, mul_one, Complex.ofReal_neg, sphJ0,
    Complex.ofReal_div, Complex.ofReal_sin]
  rw [Complex.sin]
  have h1 : Complex.I * -(x : ℂ) = -(x : ℂ) * Complex.I := by ring
  have h2 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := by ring
  rw [h1, h2]
  field_simp [hxc]

private lemma integral_Ioo_sin_cube_exp (x : ℝ) (hx : x ≠ 0) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
      (Real.sin θ : ℂ) ^ 3 * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ)) =
      4 * ((sphJ1 x / x : ℝ) : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  let P : ℝ → ℂ := fun θ =>
    (Complex.I / (x : ℂ)) * (Real.sin θ : ℂ) ^ 2 +
    (2 / (x : ℂ) ^ 2) * (Real.cos θ : ℂ) +
    2 * Complex.I / (x : ℂ) ^ 3
  let F : ℝ → ℂ := fun θ => P θ * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ))
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F
        ((Real.sin θ : ℂ) ^ 3 * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ))) θ := by
    intro θ _
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
      (Real.hasDerivAt_sin θ).ofReal_comp
    have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
      simpa using (Real.hasDerivAt_cos θ).ofReal_comp
    have hP : HasDerivAt P
        ((Complex.I / (x : ℂ)) * (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) +
          (2 / (x : ℂ) ^ 2) * (-(Real.sin θ : ℂ))) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (Complex.I / (x : ℂ)) * (Real.sin t : ℂ) ^ 2)
          ((Complex.I / (x : ℂ)) * (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ))) θ := by
        have h := (hsin.pow 2).const_mul (Complex.I / (x : ℂ))
        simpa [pow_one] using h
      have h2 : HasDerivAt (fun t : ℝ => (2 / (x : ℂ) ^ 2) * (Real.cos t : ℂ))
          ((2 / (x : ℂ) ^ 2) * (-(Real.sin θ : ℂ))) θ :=
        hcos.const_mul _
      have h3 : HasDerivAt (fun _ : ℝ => 2 * Complex.I / (x : ℂ) ^ 3) 0 θ :=
        hasDerivAt_const θ _
      have hadd := (h1.add h2).add h3
      rw [add_zero] at hadd
      exact hadd
    have harg : HasDerivAt (fun t : ℝ => Complex.I * ((x * Real.cos t : ℝ) : ℂ))
        (Complex.I * ((x * (-Real.sin θ) : ℝ) : ℂ)) θ := by
      have h1 : HasDerivAt (fun t : ℝ => x * Real.cos t) (x * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul x
      exact h1.ofReal_comp.const_mul Complex.I
    have hmul := hP.mul harg.cexp
    have hderiv :
        ((Complex.I / (x : ℂ)) * (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) +
          (2 / (x : ℂ) ^ 2) * -(Real.sin θ : ℂ)) *
          Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ)) +
        P θ * (Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ)) *
          (Complex.I * ((x * -Real.sin θ : ℝ) : ℂ))) =
        (Real.sin θ : ℂ) ^ 3 * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ)) := by
      simp only [P]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hxc]
      ring_nf
      rw [hI2]
      ring
    rw [← hderiv]
    exact hmul
  have hint : IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ : ℂ) ^ 3 * Complex.exp (Complex.I * ((x * Real.cos θ : ℝ) : ℂ)))
      volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    exact ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 3).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, P, Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero]
  simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, mul_one,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, sphJ1, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_sin, Complex.ofReal_cos]
  rw [Complex.sin, Complex.cos]
  have h1 : Complex.I * -(x : ℂ) = -(x : ℂ) * Complex.I := by ring
  have h2 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := by ring
  rw [h1, h2]
  field_simp [hxc]
  ring

/-! ### 4. Elementary Bessel cancellation bounds for all `x > 0` -/

private lemma abs_sin_sub_mul_cos_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin x - x * Real.cos x| ≤ x ^ 3 / 3 := by
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
    intro t _
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    have hderiv : Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t := by ring
    rw [← hderiv]
    exact h1.sub h2
  have hint : IntervalIntegrable (fun t : ℝ => t * Real.sin t) volume 0 x :=
    (continuous_id.mul Real.continuous_sin).intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  simp only [Real.sin_zero, zero_mul, sub_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) x, ‖t * Real.sin t‖ ≤ t ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
    have hsin : |Real.sin t| ≤ t := by
      simpa [abs_of_nonneg ht.1] using Real.abs_sin_le_abs (x := t)
    nlinarith [ht.1]
  have hle := intervalIntegral.norm_integral_le_of_norm_le hx
    (Filter.Eventually.of_forall fun t ht => hbound t ⟨ht.1.le, ht.2⟩)
    ((continuous_pow 2).intervalIntegrable (μ := volume) 0 x)
  rw [Real.norm_eq_abs] at hle
  have hint2 : ∫ t in (0 : ℝ)..x, t ^ 2 = x ^ 3 / 3 := by
    simp; norm_num
  linarith

private lemma abs_bessel_cancel_le {x : ℝ} (hx : 0 ≤ x) :
    |(3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x| ≤ x ^ 5 / 15 := by
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s => (3 - s ^ 2) * Real.sin s - 3 * s * Real.cos s)
        (t * (Real.sin t - t * Real.cos t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => 3 - s ^ 2) (0 - (2 * t ^ (2 - 1) * 1)) t :=
      (hasDerivAt_const t (3 : ℝ)).sub ((hasDerivAt_id t).pow 2)
    have h2 : HasDerivAt (fun s : ℝ => 3 * s) (3 * 1) t :=
      (hasDerivAt_id t).const_mul (3 : ℝ)
    have hsub := (h1.mul (Real.hasDerivAt_sin t)).sub (h2.mul (Real.hasDerivAt_cos t))
    have hderiv :
        ((0 - 2 * t ^ (2 - 1) * 1) * Real.sin t + (3 - t ^ 2) * Real.cos t) -
          (3 * 1 * Real.cos t + 3 * t * -Real.sin t) =
        t * (Real.sin t - t * Real.cos t) := by
      norm_num; ring
    rw [← hderiv]
    exact hsub
  have hint : IntervalIntegrable (fun t : ℝ => t * (Real.sin t - t * Real.cos t)) volume 0 x :=
    (continuous_id.mul (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos))).intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  simp only [Real.sin_zero, mul_zero, zero_mul, sub_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) x, ‖t * (Real.sin t - t * Real.cos t)‖ ≤ t ^ 4 / 3 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
    have hg := abs_sin_sub_mul_cos_le ht.1
    nlinarith [ht.1]
  have hle := intervalIntegral.norm_integral_le_of_norm_le hx
    (Filter.Eventually.of_forall fun t ht => hbound t ⟨ht.1.le, ht.2⟩)
    (((continuous_pow 4).div_const 3).intervalIntegrable (μ := volume) 0 x)
  rw [Real.norm_eq_abs] at hle
  have hint4 : ∫ t in (0 : ℝ)..x, t ^ 4 / 3 = x ^ 5 / 15 := by
    rw [intervalIntegral.integral_div]
    simp; ring
  linarith

private lemma abs_sphJ0_le {x : ℝ} (hx : 0 < x) : |sphJ0 x| ≤ 1 := by
  unfold sphJ0
  rw [abs_div, abs_of_pos hx, div_le_one hx]
  simpa [abs_of_pos hx] using Real.abs_sin_le_abs (x := x)

private lemma abs_sphJ1_div_le {x : ℝ} (hx : 0 < x) : |sphJ1 x / x| ≤ 1 / 3 := by
  have heq : sphJ1 x / x = (Real.sin x - x * Real.cos x) / x ^ 3 := by
    unfold sphJ1; field_simp [hx.ne']
  rw [heq, abs_div, abs_of_pos (pow_pos hx 3), div_le_iff₀ (pow_pos hx 3)]
  have := abs_sin_sub_mul_cos_le hx.le
  linarith

private lemma radial_integrand_bound {k K r : ℝ} (hk : 0 < k) (hK : 0 < K) (hr : 0 < r) :
    ‖(r : ℂ) ^ 2 *
      (greenPerp k r * (sphJ0 (K * r) : ℂ) +
        (greenPar k r - greenPerp k r) * ((sphJ1 (K * r) / (K * r) : ℝ) : ℂ))‖ ≤
      ((2 * (K / k) + (K / k) ^ 2 / 15 + 4 / 3) / (4 * Real.pi)) * r := by
  set x := K * r
  have hx : 0 < x := mul_pos hK hr
  have hkr : 0 < k * r := mul_pos hk hr
  have hkrc : ((k * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkr.ne'
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpic : (4 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  set f : ℝ := 3 * (sphJ1 x / x) - sphJ0 x
  set A : ℂ := Complex.I / ((k * r : ℝ) : ℂ) - 1 / ((k * r : ℝ) : ℂ) ^ 2
  have halg : (r : ℂ) ^ 2 *
      (greenPerp k r * (sphJ0 x : ℂ) +
        (greenPar k r - greenPerp k r) * ((sphJ1 x / x : ℝ) : ℂ)) =
      (r : ℂ) * Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) / (4 * (Real.pi : ℂ)) *
        (A * (f : ℂ) + (((sphJ1 x / x - sphJ0 x : ℝ) : ℂ))) := by
    unfold greenPerp greenPar
    simp only [A, f, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hrc, hpic]
    ring
  rw [halg, norm_mul, norm_div, norm_mul]
  have hexp_norm : ‖Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I (k * r)
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have h4pi_norm : ‖(4 * (Real.pi : ℂ))‖ = 4 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hexp_norm, hr_norm, h4pi_norm, mul_one]
  have hf_eq : f = ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 3 := by
    simp only [f, sphJ1, sphJ0]
    field_simp [hx.ne']
    ring
  have hf_small : |f| ≤ x ^ 2 / 15 := by
    rw [hf_eq, abs_div, abs_of_pos (pow_pos hx 3), div_le_iff₀ (pow_pos hx 3)]
    have h := abs_bessel_cancel_le hx.le
    calc |(3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x| ≤ x ^ 5 / 15 := h
      _ = x ^ 2 / 15 * x ^ 3 := by ring
  have hf_big : |f| ≤ 2 := by
    calc |f| = |3 * (sphJ1 x / x) - sphJ0 x| := rfl
      _ ≤ |3 * (sphJ1 x / x)| + |sphJ0 x| := abs_sub _ _
      _ = 3 * |sphJ1 x / x| + |sphJ0 x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 3 * (1 / 3) + 1 := add_le_add (mul_le_mul_of_nonneg_left (abs_sphJ1_div_le hx) (by norm_num))
          (abs_sphJ0_le hx)
      _ = 2 := by norm_num
  have hf_div_x : |f| / x ≤ 2 := by
    by_cases hx1 : x ≤ 1
    · rw [div_le_iff₀ hx]
      calc |f| ≤ x ^ 2 / 15 := hf_small
        _ ≤ 2 * x := by nlinarith
    · push Not at hx1
      rw [div_le_iff₀ hx]
      linarith
  have hf_div_x2 : |f| / x ^ 2 ≤ 1 / 15 := by
    rw [div_le_iff₀ (sq_pos_of_pos hx)]
    linarith
  have hAf : ‖A * (f : ℂ)‖ ≤ 2 * (K / k) + (K / k) ^ 2 / 15 := by
    have h1 : A * (f : ℂ) =
        (Complex.I / ((k * r : ℝ) : ℂ)) * (f : ℂ) - (1 / ((k * r : ℝ) : ℂ) ^ 2) * (f : ℂ) := by
      simp only [A]; ring
    rw [h1]
    have htri := norm_sub_le ((Complex.I / ((k * r : ℝ) : ℂ)) * (f : ℂ))
      ((1 / ((k * r : ℝ) : ℂ) ^ 2) * (f : ℂ))
    have ht1 : ‖(Complex.I / ((k * r : ℝ) : ℂ)) * (f : ℂ)‖ = |f| / (k * r) := by
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hkr]
      ring
    have ht2 : ‖(1 / ((k * r : ℝ) : ℂ) ^ 2) * (f : ℂ)‖ = |f| / (k * r) ^ 2 := by
      rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hkr]
      ring
    have hb1 : |f| / (k * r) ≤ 2 * (K / k) := by
      have : |f| / (k * r) = (|f| / x) * (K / k) := by
        simp only [x]; field_simp [hk.ne', hK.ne', hr.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right hf_div_x (div_nonneg hK.le hk.le)
    have hb2 : |f| / (k * r) ^ 2 ≤ (K / k) ^ 2 / 15 := by
      have : |f| / (k * r) ^ 2 = (|f| / x ^ 2) * (K / k) ^ 2 := by
        simp only [x]; field_simp [hk.ne', hK.ne', hr.ne']
      rw [this]
      have := mul_le_mul_of_nonneg_right hf_div_x2 (sq_nonneg (K / k))
      linarith
    linarith
  have hrem : ‖((sphJ1 x / x - sphJ0 x : ℝ) : ℂ)‖ ≤ 4 / 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |sphJ1 x / x - sphJ0 x| ≤ |sphJ1 x / x| + |sphJ0 x| := abs_sub _ _
      _ ≤ 1 / 3 + 1 := add_le_add (abs_sphJ1_div_le hx) (abs_sphJ0_le hx)
      _ = 4 / 3 := by norm_num
  have hsum : ‖A * (f : ℂ) + ((sphJ1 x / x - sphJ0 x : ℝ) : ℂ)‖ ≤
      2 * (K / k) + (K / k) ^ 2 / 15 + 4 / 3 := by
    calc _ ≤ ‖A * (f : ℂ)‖ + ‖((sphJ1 x / x - sphJ0 x : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (2 * (K / k) + (K / k) ^ 2 / 15) + 4 / 3 := add_le_add hAf hrem
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hr.le (by positivity : (0 : ℝ) ≤ 4 * Real.pi))
  calc r / (4 * Real.pi) * ‖A * (f : ℂ) + ((sphJ1 x / x - sphJ0 x : ℝ) : ℂ)‖
      ≤ r / (4 * Real.pi) * (2 * (K / k) + (K / k) ^ 2 / 15 + 4 / 3) := hmul
    _ = (2 * (K / k) + (K / k) ^ 2 / 15 + 4 / 3) / (4 * Real.pi) * r := by ring

/-! ### 5. Reduction of `kellerTrunc` for `ε > 0` -/

private lemma kellerTrunc_eq_radial {k K ε : ℝ} (hk : 0 < k) (hK : 0 < K) (hε : 0 < ε)
    (h2 : ℝ → ℝ) (hmeas : Measurable h2)
    (hint : IntegrableOn (fun r => r * h2 r) (Set.Ioi 0))
    (u e : E3) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : inner ℝ u e = 0) :
    kellerTrunc k K h2 u e ε =
      4 * Real.pi * ∫ r in Set.Ioi ε, (r : ℂ) ^ 2 * (h2 r : ℂ) *
        (greenPerp k r * (sphJ0 (K * r) : ℂ) +
          (greenPar k r - greenPerp k r) * ((sphJ1 (K * r) / (K * r) : ℝ) : ℂ)) := by
  let U := frameIso u e hu he hue
  have hU_rot : kellerTrunc k K h2 u e ε =
      ∫ y in {y : E3 | ε < ‖y‖},
        quadForm (greenReg k (U y)) e * (h2 ‖y‖ : ℂ) *
          Complex.exp (Complex.I * ((K * y 2 : ℝ) : ℂ)) := by
    unfold kellerTrunc
    have hmp := U.measurePreserving
    have hpre : U ⁻¹' {r : E3 | ε < ‖r‖} = {y : E3 | ε < ‖y‖} := by
      ext y; simp
    have h := (hmp.setIntegral_preimage_emb U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun r : E3 => quadForm (greenReg k r) e * (h2 ‖r‖ : ℂ) *
        Complex.exp (Complex.I * ((K * inner ℝ u r : ℝ) : ℂ)))
      {r : E3 | ε < ‖r‖}).symm
    rw [hpre] at h
    rw [h]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const continuous_norm.measurable) ?_
    intro y _
    simp [U, frameIso_inner_u]
  rw [hU_rot]
  let g : E3 → ℂ := fun y =>
    quadForm (greenReg k (U y)) e * (h2 ‖y‖ : ℂ) *
      Complex.exp (Complex.I * ((K * y 2 : ℝ) : ℂ))
  have hgp_bound : ∀ r : ℝ, ε < r →
      ‖greenPerp k r‖ ≤ (1 / (k * ε) + 1 / (k * ε) ^ 2 + 1) / (4 * Real.pi * r) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hε hr
    have hkr : 0 < k * r := mul_pos hk hr_pos
    have hke : 0 < k * ε := mul_pos hk hε
    have hke_le : k * ε ≤ k * r := mul_le_mul_of_nonneg_left hr.le hk.le
    unfold greenPerp
    rw [norm_div, norm_mul, norm_neg]
    have hexp_n : ‖Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (k * r)
    have hden_n : ‖(4 * (Real.pi : ℂ) * (r : ℂ))‖ = 4 * Real.pi * r := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hr_pos]
    rw [hexp_n, mul_one, hden_n]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : ‖Complex.I / ((k * r : ℝ) : ℂ) - 1 / ((k * r : ℝ) : ℂ) ^ 2 + 1‖ ≤
        ‖Complex.I / ((k * r : ℝ) : ℂ)‖ + ‖1 / ((k * r : ℝ) : ℂ) ^ 2‖ + ‖(1 : ℂ)‖ := by
      calc _ ≤ ‖Complex.I / ((k * r : ℝ) : ℂ) - 1 / ((k * r : ℝ) : ℂ) ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
    have h2' : ‖Complex.I / ((k * r : ℝ) : ℂ)‖ = 1 / (k * r) := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkr]
    have h3' : ‖1 / ((k * r : ℝ) : ℂ) ^ 2‖ = 1 / (k * r) ^ 2 := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkr]
    rw [h2', h3', norm_one] at h1
    have hd1 : 1 / (k * r) ≤ 1 / (k * ε) := one_div_le_one_div_of_le hke hke_le
    have hd2 : 1 / (k * r) ^ 2 ≤ 1 / (k * ε) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hke) (sq_le_sq' (by linarith) hke_le)
    linarith
  have hgl_bound : ∀ r : ℝ, ε < r →
      ‖greenPar k r‖ ≤ 2 * (1 / (k * ε) + 1 / (k * ε) ^ 2) / (4 * Real.pi * r) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hε hr
    have hkr : 0 < k * r := mul_pos hk hr_pos
    have hke : 0 < k * ε := mul_pos hk hε
    have hke_le : k * ε ≤ k * r := mul_le_mul_of_nonneg_left hr.le hk.le
    unfold greenPar
    rw [norm_div, norm_mul, norm_mul]
    have hexp_n : ‖Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (k * r)
    have hden_n : ‖(4 * (Real.pi : ℂ) * (r : ℂ))‖ = 4 * Real.pi * r := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hr_pos]
    rw [hexp_n, mul_one, hden_n, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := norm_sub_le (Complex.I / ((k * r : ℝ) : ℂ)) (1 / ((k * r : ℝ) : ℂ) ^ 2)
    have h2' : ‖Complex.I / ((k * r : ℝ) : ℂ)‖ = 1 / (k * r) := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkr]
    have h3' : ‖1 / ((k * r : ℝ) : ℂ) ^ 2‖ = 1 / (k * r) ^ 2 := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkr]
    rw [h2', h3'] at h1
    have hd1 : 1 / (k * r) ≤ 1 / (k * ε) := one_div_le_one_div_of_le hke hke_le
    have hd2 : 1 / (k * r) ^ 2 ≤ 1 / (k * ε) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hke) (sq_le_sq' (by linarith) hke_le)
    linarith
  have hprod_int : IntegrableOn
      (fun p : ℝ × (ℝ × ℝ) =>
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          g (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])))
      (Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))) := by
    let C : ℝ := (4 * (1 / (k * ε) + 1 / (k * ε) ^ 2) + 2) / (4 * Real.pi)
    have hdom_r : IntegrableOn (fun r : ℝ => C * ‖r * h2 r‖) (Set.Ioi ε) :=
      ((hint.mono_set (Set.Ioi_subset_Ioi hε.le)).norm).const_mul C
    have hdom_ang : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ))
        (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) := by
      refine integrableOn_const (hs := ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp only [Real.volume_Ioo, sub_zero]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hdom : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => (C * ‖p.1 * h2 p.1‖) * (1 : ℝ))
        (Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hdom_r.integrable.mul_prod hdom_ang.integrable
    have hmeas_g : Measurable (fun p : ℝ × (ℝ × ℝ) =>
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          g (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2]))) := by
      have hsph_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · exact ((continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
            (Real.continuous_cos.comp (continuous_snd.comp continuous_snd)))
        · exact ((continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
            (Real.continuous_sin.comp (continuous_snd.comp continuous_snd)))
        · exact continuous_fst.mul (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
      have hg_meas : Measurable g := by
        have hq_meas : Measurable (fun y : E3 => quadForm (greenReg k (U y)) e) := by
          have hgr_eq : (fun y : E3 => quadForm (greenReg k (U y)) e) =
              fun y => greenPerp k ‖y‖ +
                (greenPar k ‖y‖ - greenPerp k ‖y‖) * ((‖y‖⁻¹ * y 0 : ℝ) : ℂ) ^ 2 := by
            ext y
            rw [quadForm_greenReg k (U y) e he, U.norm_map, frameIso_inner_e]
          rw [hgr_eq]
          have hgp_m : Measurable (fun y : E3 => greenPerp k ‖y‖) := by
            unfold greenPerp
            fun_prop
          have hgl_m : Measurable (fun y : E3 => greenPar k ‖y‖) := by
            unfold greenPar
            fun_prop
          have hc_m : Measurable (fun y : E3 => ((‖y‖⁻¹ * y 0 : ℝ) : ℂ) ^ 2) := by
            have h0 : Measurable (fun y : E3 => y 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
            exact (Complex.continuous_ofReal.measurable.comp
              ((continuous_norm.measurable.inv).mul h0)).pow_const 2
          exact hgp_m.add ((hgl_m.sub hgp_m).mul hc_m)
        have hh2_m : Measurable (fun y : E3 => (h2 ‖y‖ : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (hmeas.comp continuous_norm.measurable)
        have hexp_m : Measurable (fun y : E3 => Complex.exp (Complex.I * ((K * y 2 : ℝ) : ℂ))) := by
          have h2p : Measurable (fun y : E3 => y 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
          exact Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul h2p)))
        exact (hq_meas.mul hh2_m).mul hexp_m
      have hjac_m : Measurable (fun p : ℝ × (ℝ × ℝ) => ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ)) := by
        fun_prop
      exact hjac_m.mul (hg_meas.comp hsph_cont.measurable)
    refine hdom.mono' hmeas_g.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo))]
    refine Filter.Eventually.of_forall fun p hp => ?_
    rcases hp with ⟨hr, hθ, hφ⟩
    have hr_pos : 0 < p.1 := lt_trans hε hr
    have hnorm_y : ‖WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])‖ = p.1 :=
      norm_toLp_sphFun ![p.1, p.2.1, p.2.2] hr_pos.le
    simp only [g, mul_one]
    rw [quadForm_greenReg k _ e he, U.norm_map, frameIso_inner_e, hnorm_y]
    have hsin_le : |Real.sin p.2.1| ≤ 1 := Real.abs_sin_le_one _
    have hcoord0 : (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])) 0 =
        p.1 * Real.sin p.2.1 * Real.cos p.2.2 := rfl
    rw [hcoord0]
    have htrig_le : ‖(((p.1⁻¹ * (p.1 * Real.sin p.2.1 * Real.cos p.2.2)) : ℝ) : ℂ) ^ 2‖ ≤ 1 := by
      have : p.1⁻¹ * (p.1 * Real.sin p.2.1 * Real.cos p.2.2) = Real.sin p.2.1 * Real.cos p.2.2 := by
        field_simp [hr_pos.ne']
      rw [this, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have h1 : |Real.sin p.2.1| * |Real.cos p.2.2| ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
              (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      have h0 : 0 ≤ |Real.sin p.2.1| * |Real.cos p.2.2| :=
        mul_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith
    have hq_le : ‖greenPerp k p.1 + (greenPar k p.1 - greenPerp k p.1) *
        (((p.1⁻¹ * (p.1 * Real.sin p.2.1 * Real.cos p.2.2)) : ℝ) : ℂ) ^ 2‖ ≤ C / p.1 := by
      have hgp := hgp_bound p.1 hr
      have hgl := hgl_bound p.1 hr
      have htri : ‖greenPerp k p.1 + (greenPar k p.1 - greenPerp k p.1) *
          (((p.1⁻¹ * (p.1 * Real.sin p.2.1 * Real.cos p.2.2)) : ℝ) : ℂ) ^ 2‖ ≤
          ‖greenPerp k p.1‖ + (‖greenPar k p.1‖ + ‖greenPerp k p.1‖) * 1 := by
        calc _ ≤ ‖greenPerp k p.1‖ + ‖(greenPar k p.1 - greenPerp k p.1) *
              (((p.1⁻¹ * (p.1 * Real.sin p.2.1 * Real.cos p.2.2)) : ℝ) : ℂ) ^ 2‖ := norm_add_le _ _
          _ = ‖greenPerp k p.1‖ + ‖greenPar k p.1 - greenPerp k p.1‖ *
              ‖(((p.1⁻¹ * (p.1 * Real.sin p.2.1 * Real.cos p.2.2)) : ℝ) : ℂ) ^ 2‖ := by rw [norm_mul]
          _ ≤ ‖greenPerp k p.1‖ + (‖greenPar k p.1‖ + ‖greenPerp k p.1‖) * 1 := by
              gcongr
              exact norm_sub_le _ _
      have hC_eq : C / p.1 = (4 * (1 / (k * ε) + 1 / (k * ε) ^ 2) + 2) / (4 * Real.pi * p.1) := by
        simp only [C]; ring
      rw [hC_eq]
      have hsum_le : 2 * ((1 / (k * ε) + 1 / (k * ε) ^ 2 + 1) / (4 * Real.pi * p.1)) +
          2 * (1 / (k * ε) + 1 / (k * ε) ^ 2) / (4 * Real.pi * p.1) =
          (4 * (1 / (k * ε) + 1 / (k * ε) ^ 2) + 2) / (4 * Real.pi * p.1) := by ring
      linarith
    have hexp_n : ‖Complex.exp (Complex.I * ((K * (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])) 2 : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, norm_mul, hexp_n, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (sq_nonneg p.1)]
    have hr_abs : ‖p.1 * h2 p.1‖ = p.1 * |h2 p.1| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
    rw [hr_abs]
    have hC_nonneg : 0 ≤ C := by positivity
    rw [← mul_assoc]
    calc p.1 ^ 2 * |Real.sin p.2.1| *
          ‖greenPerp k p.1 + (greenPar k p.1 - greenPerp k p.1) *
            (((p.1⁻¹ * (p.1 * Real.sin p.2.1 * Real.cos p.2.2)) : ℝ) : ℂ) ^ 2‖ * |h2 p.1|
        ≤ p.1 ^ 2 * 1 * (C / p.1) * |h2 p.1| := by gcongr
      _ = C * (p.1 * |h2 p.1|) := by field_simp [hr_pos.ne']
  rw [setIntegral_exterior_eq_spherical hε.le g hprod_int]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr_pos : 0 < r := lt_trans hε hr
  have hKr_ne : K * r ≠ 0 := (mul_pos hK hr_pos).ne'
  have h_inner_phi : ∀ θ : ℝ,
      ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ((r ^ 2 * Real.sin θ : ℝ) : ℂ) * g (WithLp.toLp 2 (sphFun ![r, θ, φ])) =
      (r : ℂ) ^ 2 * (h2 r : ℂ) *
        (greenPerp k r * (2 * Real.pi * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * ((K * r * Real.cos θ : ℝ) : ℂ)))) +
          (greenPar k r - greenPerp k r) * (Real.pi * ((Real.sin θ : ℂ) ^ 3 * Complex.exp (Complex.I * ((K * r * Real.cos θ : ℝ) : ℂ))))) := by
    intro θ
    have hnorm_y : ∀ φ, ‖WithLp.toLp 2 (sphFun ![r, θ, φ])‖ = r := fun φ =>
      norm_toLp_sphFun ![r, θ, φ] hr_pos.le
    have hfun : ∀ φ : ℝ,
        ((r ^ 2 * Real.sin θ : ℝ) : ℂ) * g (WithLp.toLp 2 (sphFun ![r, θ, φ])) =
        ((r : ℂ) ^ 2 * (h2 r : ℂ) * greenPerp k r * (Real.sin θ : ℂ) *
            Complex.exp (Complex.I * ((K * r * Real.cos θ : ℝ) : ℂ))) * (1 : ℂ) +
        ((r : ℂ) ^ 2 * (h2 r : ℂ) * (greenPar k r - greenPerp k r) * (Real.sin θ : ℂ) ^ 3 *
            Complex.exp (Complex.I * ((K * r * Real.cos θ : ℝ) : ℂ))) * ((Real.cos φ : ℝ) : ℂ) ^ 2 := by
      intro φ
      simp only [g]
      rw [quadForm_greenReg k _ e he, U.norm_map, frameIso_inner_e, hnorm_y φ]
      have h0 : (WithLp.toLp 2 (sphFun ![r, θ, φ])) 0 = r * Real.sin θ * Real.cos φ := rfl
      have h2c : sphFun ![r, θ, φ] 2 = r * Real.cos θ := rfl
      rw [h0, h2c]
      have hsimp : r⁻¹ * (r * Real.sin θ * Real.cos φ) = Real.sin θ * Real.cos φ := by
        field_simp [hr_pos.ne']
      rw [hsimp]
      have hKmul : K * (r * Real.cos θ) = K * r * Real.cos θ := by ring
      rw [hKmul]
      push_cast
      ring
    simp_rw [hfun]
    have hint1 : IntegrableOn (fun _φ : ℝ =>
        ((r : ℂ) ^ 2 * (h2 r : ℂ) * greenPerp k r * (Real.sin θ : ℂ) *
          Complex.exp (Complex.I * ((K * r * Real.cos θ : ℝ) : ℂ))) * (1 : ℂ))
        (Set.Ioo 0 (2 * Real.pi)) := by
      refine integrableOn_const (hs := ?_)
      simp only [Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_ne_top
    have hint2 : IntegrableOn (fun φ : ℝ =>
        ((r : ℂ) ^ 2 * (h2 r : ℂ) * (greenPar k r - greenPerp k r) * (Real.sin θ : ℂ) ^ 3 *
          Complex.exp (Complex.I * ((K * r * Real.cos θ : ℝ) : ℂ))) * ((Real.cos φ : ℝ) : ℂ) ^ 2)
        (Set.Ioo 0 (2 * Real.pi)) := by
      refine (Continuous.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
      exact continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_cos).pow 2)
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      integral_Ioo_one_two_pi, integral_Ioo_cos_sq_two_pi]
    ring
  simp_rw [h_inner_phi]
  rw [integral_const_mul]
  have hint_t1 : IntegrableOn (fun θ : ℝ =>
      greenPerp k r * (2 * (Real.pi : ℂ) * ((Real.sin θ : ℂ) *
        Complex.exp (Complex.I * ((K * r * Real.cos θ : ℝ) : ℂ)))))
      (Set.Ioo 0 Real.pi) := by
    refine (Continuous.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
    exact continuous_const.mul (continuous_const.mul
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos))))))
  have hint_t2 : IntegrableOn (fun θ : ℝ =>
      (greenPar k r - greenPerp k r) * ((Real.pi : ℂ) * ((Real.sin θ : ℂ) ^ 3 *
        Complex.exp (Complex.I * ((K * r * Real.cos θ : ℝ) : ℂ)))))
      (Set.Ioo 0 Real.pi) := by
    refine (Continuous.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
    exact continuous_const.mul (continuous_const.mul
      (((Complex.continuous_ofReal.comp Real.continuous_sin).pow 3).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos))))))
  rw [integral_add hint_t1 hint_t2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_Ioo_sin_exp (K * r) hKr_ne, integral_Ioo_sin_cube_exp (K * r) hKr_ne]
  ring

end SolKeller

theorem solution (n0 k K : ℝ) (hn0 : 0 < n0) (hk : 0 < k) (hK : 0 < K) (t0 : ℂ)
    (h2 : ℝ → ℝ) (hmeas : Measurable h2) (hint : IntegrableOn (fun r => r * h2 r) (Set.Ioi 0))
    (hg2 : ∀ r, -1 ≤ h2 r) (u e : E3) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : inner ℝ u e = 0) :
    Tendsto (fun ε => (n0 : ℂ) ^ 2 * t0 ^ 2 * kellerTrunc k K h2 u e ε) (𝓝[>] 0)
      (𝓝 (4 * Real.pi * (n0 : ℂ) ^ 2 * t0 ^ 2 *
        ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ 2 * (h2 r : ℂ) *
          (greenPerp k r * (sphJ0 (K * r) : ℂ) +
            (greenPar k r - greenPerp k r) * ((sphJ1 (K * r) / (K * r) : ℝ) : ℂ)))) := by
  let F : ℝ → ℂ := fun r =>
    (r : ℂ) ^ 2 * (h2 r : ℂ) *
      (greenPerp k r * (sphJ0 (K * r) : ℂ) +
        (greenPar k r - greenPerp k r) * ((sphJ1 (K * r) / (K * r) : ℝ) : ℂ))
  have hF_meas : Measurable F := by
    unfold F greenPerp greenPar sphJ0 sphJ1
    fun_prop
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) := by
    let C : ℝ := (2 * (K / k) + (K / k) ^ 2 / 15 + 4 / 3) / (4 * Real.pi)
    refine (hint.norm.const_mul C).mono' hF_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun r hr => ?_
    have hr_pos : 0 < r := hr
    have hb := SolKeller.radial_integrand_bound hk hK hr_pos
    have hF_eq : F r = ((r : ℂ) ^ 2 *
        (greenPerp k r * (sphJ0 (K * r) : ℂ) +
          (greenPar k r - greenPerp k r) * ((sphJ1 (K * r) / (K * r) : ℝ) : ℂ))) * (h2 r : ℂ) := by
      simp only [F]; ring
    rw [hF_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos hr_pos]
    calc _ ≤ (C * r) * |h2 r| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = C * (r * |h2 r|) := by ring
  have h_tendsto_rad :
      Tendsto (fun ε : ℝ => ∫ r in Set.Ioi ε, F r) (𝓝[>] 0) (𝓝 (∫ r in Set.Ioi (0 : ℝ), F r)) := by
    have h_eq : ∀ ε : ℝ, ∫ r in Set.Ioi ε, F r = ∫ r : ℝ, (Set.Ioi ε).indicator F r := fun ε =>
      (integral_indicator measurableSet_Ioi).symm
    simp_rw [h_eq]
    have hbound_int : Integrable (fun r : ℝ => ‖(Set.Ioi (0 : ℝ)).indicator F r‖) volume := by
      have := (integrable_indicator_iff measurableSet_Ioi).mpr hF_int
      exact this.norm
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r : ℝ => ‖(Set.Ioi (0 : ℝ)).indicator F r‖) ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun ε =>
        (hF_meas.indicator measurableSet_Ioi).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun ε hε => Filter.Eventually.of_forall fun r => ?_
      by_cases hr : r ∈ Set.Ioi ε
      · have hr0 : r ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_trans hε hr)
        simp [Set.indicator_of_mem hr, Set.indicator_of_mem hr0]
      · simp [Set.indicator_of_notMem hr]
    · refine Filter.Eventually.of_forall fun r => ?_
      by_cases hr : r ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hr]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
        have hmem : r ∈ Set.Ioi ε := hε.2
        rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hr]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hnot : r ∉ Set.Ioi ε := by
          simp only [Set.mem_Ioi, not_lt] at hr ⊢
          have hε0 : (0 : ℝ) < ε := hε
          linarith
        rw [Set.indicator_of_notMem hnot]
  have h_congr : (fun ε => (n0 : ℂ) ^ 2 * t0 ^ 2 * kellerTrunc k K h2 u e ε) =ᶠ[𝓝[>] 0]
      (fun ε => (4 * Real.pi * (n0 : ℂ) ^ 2 * t0 ^ 2) * ∫ r in Set.Ioi ε, F r) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [SolKeller.kellerTrunc_eq_radial hk hK hε h2 hmeas hint u e hu he hue]
    simp only [F]
    ring
  exact (h_tendsto_rad.const_mul (4 * Real.pi * (n0 : ℂ) ^ 2 * t0 ^ 2)).congr' h_congr.symm
