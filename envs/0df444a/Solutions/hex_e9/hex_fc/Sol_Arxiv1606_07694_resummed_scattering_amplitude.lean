-- Prove2me | solution 1 for Arxiv1606_07694.resummed_scattering_amplitude
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T20:32:51.082308+00:00
-- url     : https://prove2.me/submissions/e0fb7a2e-3c79-40fe-8c3f-d5c5c8a4c66f

import Mathlib
import Definitions.hex_d9.hex_26.Def_Arxiv1606_07694_Basic
import Theorems.hex_34.hex_2d.Thm_Arxiv1606_07694_taylor_coefficient_recursions
import Theorems.hex_10.hex_84.Thm_Arxiv1606_07694_series_term_position_space

open MeasureTheory Complex
open scoped LineDeriv
open Arxiv1606_07694

private noncomputable def toComplex (h : SchwartzMap Vec2 ℝ) : SchwartzMap Vec2 ℂ :=
  h.postcompCLM Complex.ofRealCLM

private noncomputable def eVec (μ : Fin 2) : Vec2 :=
  EuclideanSpace.single μ (1 : ℝ)

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma lineDeriv_toComplex (h : SchwartzMap Vec2 ℝ) (μ : Fin 2) (x : Vec2) :
    (∂_{eVec μ} (toComplex h)) x = (heightPartial h μ x : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : HasFDerivAt (fun y : Vec2 => (toComplex h) y)
      (Complex.ofRealCLM.comp (fderiv ℝ (h : Vec2 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (h.hasFDerivAt x)
  rw [hf.fderiv]
  rfl

private lemma hasSum_exp_complex (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
  simpa [Complex.exp_eq_exp_ℂ] using h

private lemma hasSum_exp_real (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r
  simpa [Real.exp_eq_exp_ℝ] using h

private lemma hasSum_exp_sub_one_complex (z : ℂ) :
    HasSum (fun m : ℕ => z ^ (m + 1) / ((m + 1).factorial : ℂ)) (Complex.exp z - 1) := by
  have h := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => z ^ n / (n.factorial : ℂ))).mpr
    (hasSum_exp_complex z)
  simpa [Finset.sum_range_one] using h

private lemma norm_exp_sub_one_le_mul_exp (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hsum := hasSum_exp_sub_one_complex z
  have hdom : HasSum (fun m : ℕ => ‖z‖ * (‖z‖ ^ m / (m.factorial : ℝ))) (‖z‖ * Real.exp ‖z‖) :=
    (hasSum_exp_real ‖z‖).mul_left ‖z‖
  have hle : ∀ m : ℕ, ‖z ^ (m + 1) / ((m + 1).factorial : ℂ)‖ ≤
      ‖z‖ * (‖z‖ ^ m / (m.factorial : ℝ)) := by
    intro m
    rw [norm_div, norm_pow, Complex.norm_natCast, pow_succ']
    have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    calc ‖z‖ * ‖z‖ ^ m / ((m + 1).factorial : ℝ)
        ≤ ‖z‖ * ‖z‖ ^ m / (m.factorial : ℝ) := by gcongr
      _ = ‖z‖ * (‖z‖ ^ m / (m.factorial : ℝ)) := by ring
  have hnorm_sum : Summable (fun m : ℕ => ‖z ^ (m + 1) / ((m + 1).factorial : ℂ)‖) :=
    hdom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [← hsum.tsum_eq, ← hdom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hle hdom.summable)

theorem solution (G : KernelFamily) (A : ℕ → Vec2 → Vec2 → ℂ)
    (D : ℕ → Vec2 → Vec2 → Matrix (Fin 2) (Fin 2) ℂ) (R qv : Vec2 → ℂ)
    (hG : IsSymmetricKernel G)
    (h19 : ∀ (n : ℕ) (k k0 : Vec2), HasReducedExpansion (G n k k0) (A n k k0) (D n k k0))
    (h15 : ∀ (n m : ℕ) (k k0 : Vec2) (κ : Fin n → Vec2), 1 ≤ n → n ≤ 2 →
      G (n + m) k k0 (Fin.append κ (0 : Fin m → Vec2)) = shiftFactor qv k k0 ^ m * G n k k0 κ)
    (h15zero : ∀ (m : ℕ) (k0 : Vec2), G m k0 k0 0 = shiftFactor qv k0 k0 ^ m * G 0 k0 k0 0)
    (h7 : ∀ k0 : Vec2, G 0 k0 k0 0 = R k0)
    (h : SchwartzMap Vec2 ℝ) (k k0 : Vec2) (hq : qv k0 + qv k ≠ 0) (hq0 : qv k0 ≠ 0) :
    HasSum (fun m : ℕ => seriesTerm h k k0 m (truncKernel A D (m + 1) k k0))
        (resummedRegular A D qv h k k0) ∧
      R k0 - A 1 k0 k0 / (2 * I * qv k0) = 0 := by
  obtain ⟨hA0, hA1, _hA2, hD2⟩ := taylor_coefficient_recursions G A D R qv hG h19 h15 h15zero h7
  constructor
  · let c : ℂ := shiftFactor qv k k0
    have hc_ne : c ≠ 0 := by
      dsimp only [c, shiftFactor]
      exact mul_ne_zero Complex.I_ne_zero hq
    let M : ℝ := ‖h.toBoundedContinuousFunction‖
    have hM_bound : ∀ x : Vec2, ‖h x‖ ≤ M := fun x =>
      h.toBoundedContinuousFunction.norm_coe_le_norm x
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    let hC : SchwartzMap Vec2 ℂ := toComplex h
    let dhC : Fin 2 → SchwartzMap Vec2 ℂ := fun μ => ∂_{eVec μ} hC
    let quadD : Vec2 → ℂ := fun x =>
      ∑ μ, ∑ ν, D 2 k k0 μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)
    have hquadD_cont : Continuous quadD := by
      refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
      have hdμ : Continuous (fun x : Vec2 => (heightPartial h μ x : ℂ)) := by
        simpa only [← lineDeriv_toComplex] using (dhC μ).continuous
      have hdν : Continuous (fun x : Vec2 => (heightPartial h ν x : ℂ)) := by
        simpa only [← lineDeriv_toComplex] using (dhC ν).continuous
      exact (continuous_const.mul hdμ).mul hdν
    have hquadD_int : Integrable quadD := by
      refine integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => ?_
      let Mν : ℝ := ‖(dhC ν).toBoundedContinuousFunction‖
      refine ((dhC μ).integrable.norm.const_mul (‖D 2 k k0 μ ν‖ * Mν)).mono' ?_
        (Filter.Eventually.of_forall fun x => ?_)
      · have hdμ : Continuous (fun x : Vec2 => (heightPartial h μ x : ℂ)) := by
          simpa only [← lineDeriv_toComplex] using (dhC μ).continuous
        have hdν : Continuous (fun x : Vec2 => (heightPartial h ν x : ℂ)) := by
          simpa only [← lineDeriv_toComplex] using (dhC ν).continuous
        exact ((continuous_const.mul hdμ).mul hdν).aestronglyMeasurable
      · rw [norm_mul, norm_mul, ← lineDeriv_toComplex h μ x, ← lineDeriv_toComplex h ν x]
        have hν_le : ‖(dhC ν) x‖ ≤ Mν := (dhC ν).toBoundedContinuousFunction.norm_coe_le_norm x
        calc ‖D 2 k k0 μ ν‖ * ‖(dhC μ) x‖ * ‖(dhC ν) x‖
            ≤ ‖D 2 k k0 μ ν‖ * ‖(dhC μ) x‖ * Mν := by gcongr
          _ = ‖D 2 k k0 μ ν‖ * Mν * ‖(dhC μ) x‖ := by ring
    -- Define the two position-space series integrands
    let fA : ℕ → Vec2 → ℂ := fun m x =>
      Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
        (A 1 k k0 / c * ((c * (h x : ℂ)) ^ (m + 1) / ((m + 1).factorial : ℂ)))
    let gD : ℕ → Vec2 → ℂ := fun m x =>
      Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
        ((1 / 2) * quadD x * ((c * (h x : ℂ)) ^ m / (m.factorial : ℂ)))
    let limA : Vec2 → ℂ := fun x =>
      Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
        (A 1 k k0 / c * (Complex.exp (c * (h x : ℂ)) - 1))
    let limD : Vec2 → ℂ := fun x =>
      Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
        ((1 / 2) * quadD x * Complex.exp (c * (h x : ℂ)))
    -- Dominated convergence for fA
    have hsumA : HasSum (fun m : ℕ => ∫ x : Vec2, fA m x) (∫ x : Vec2, limA x) := by
      let boundA : ℕ → Vec2 → ℝ := fun m x =>
        (‖A 1 k k0 / c‖ * ‖c‖ * ‖h x‖) * ((‖c‖ * M) ^ m / (m.factorial : ℝ))
      refine hasSum_integral_of_dominated_convergence boundA ?_ ?_ ?_ ?_ ?_
      · intro m
        have hcont : Continuous (fA m) := by
          refine Continuous.mul ?_ (continuous_const.mul ?_)
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))
          · exact ((continuous_const.mul (Complex.continuous_ofReal.comp h.continuous)).pow _).div_const _
        exact hcont.aestronglyMeasurable
      · intro m
        refine Filter.Eventually.of_forall fun x => ?_
        dsimp only [fA, boundA]
        rw [norm_mul, norm_exp_I_ofReal, one_mul, norm_mul,
          show ‖((c * (h x : ℂ)) ^ (m + 1) / ((m + 1).factorial : ℂ))‖ =
            (‖c‖ * ‖h x‖) ^ (m + 1) / ((m + 1).factorial : ℝ) by
            rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_natCast]]
        have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ m)
        have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
        have hpow_le : (‖c‖ * ‖h x‖) ^ (m + 1) ≤ (‖c‖ * ‖h x‖) * (‖c‖ * M) ^ m := by
          rw [pow_succ']
          have h1 : (‖c‖ * ‖h x‖) ^ m ≤ (‖c‖ * M) ^ m := by
            gcongr; exact hM_bound x
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc ‖A 1 k k0 / c‖ * ((‖c‖ * ‖h x‖) ^ (m + 1) / ((m + 1).factorial : ℝ))
            ≤ ‖A 1 k k0 / c‖ * (((‖c‖ * ‖h x‖) * (‖c‖ * M) ^ m) / (m.factorial : ℝ)) := by
              gcongr
          _ = ‖A 1 k k0 / c‖ * ‖c‖ * ‖h x‖ * ((‖c‖ * M) ^ m / (m.factorial : ℝ)) := by ring
      · refine Filter.Eventually.of_forall fun x => ?_
        exact (hasSum_exp_real (‖c‖ * M)).summable.mul_left _
      · have htsum : (fun x : Vec2 => ∑' m : ℕ, boundA m x) =
            fun x : Vec2 => (‖A 1 k k0 / c‖ * ‖c‖ * Real.exp (‖c‖ * M)) * ‖h x‖ := by
          ext x
          dsimp only [boundA]
          rw [tsum_mul_left, (hasSum_exp_real (‖c‖ * M)).tsum_eq]
          ring
        rw [htsum]
        exact h.integrable.norm.const_mul _
      · refine Filter.Eventually.of_forall fun x => ?_
        dsimp only [fA, limA]
        have h1 := (hasSum_exp_sub_one_complex (c * (h x : ℂ))).mul_left (A 1 k k0 / c)
        exact h1.mul_left (Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)))
    -- Dominated convergence for gD
    have hsumD : HasSum (fun m : ℕ => ∫ x : Vec2, gD m x) (∫ x : Vec2, limD x) := by
      let boundD : ℕ → Vec2 → ℝ := fun m x =>
        ((1 / 2 : ℝ) * ‖quadD x‖) * ((‖c‖ * M) ^ m / (m.factorial : ℝ))
      refine hasSum_integral_of_dominated_convergence boundD ?_ ?_ ?_ ?_ ?_
      · intro m
        have hcont : Continuous (gD m) := by
          refine Continuous.mul ?_ ((continuous_const.mul hquadD_cont).mul ?_)
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))
          · exact ((continuous_const.mul (Complex.continuous_ofReal.comp h.continuous)).pow _).div_const _
        exact hcont.aestronglyMeasurable
      · intro m
        refine Filter.Eventually.of_forall fun x => ?_
        dsimp only [gD, boundD]
        rw [norm_mul, norm_exp_I_ofReal, one_mul, norm_mul, norm_mul,
          show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, norm_div, norm_pow, norm_mul,
          Complex.norm_real, Complex.norm_natCast]
        gcongr
        exact hM_bound x
      · refine Filter.Eventually.of_forall fun x => ?_
        exact (hasSum_exp_real (‖c‖ * M)).summable.mul_left _
      · have htsum : (fun x : Vec2 => ∑' m : ℕ, boundD m x) =
            fun x : Vec2 => ((1 / 2 : ℝ) * Real.exp (‖c‖ * M)) * ‖quadD x‖ := by
          ext x
          dsimp only [boundD]
          rw [tsum_mul_left, (hasSum_exp_real (‖c‖ * M)).tsum_eq]
          ring
        rw [htsum]
        exact hquadD_int.norm.const_mul _
      · refine Filter.Eventually.of_forall fun x => ?_
        dsimp only [gD, limD]
        have h1 := (hasSum_exp_complex (c * (h x : ℂ))).mul_left ((1 / 2) * quadD x)
        exact h1.mul_left (Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)))
    -- Integrability of fA m and gD m for splitting integrals
    have hint_fA : ∀ m : ℕ, Integrable (fA m) := by
      intro m
      have hdom : Integrable (fun x : Vec2 =>
          (‖A 1 k k0 / c‖ * ‖c‖ * ((‖c‖ * M) ^ m / (m.factorial : ℝ))) * ‖h x‖) :=
        h.integrable.norm.const_mul _
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hcont : Continuous (fA m) := by
          refine Continuous.mul ?_ (continuous_const.mul ?_)
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))
          · exact ((continuous_const.mul (Complex.continuous_ofReal.comp h.continuous)).pow _).div_const _
        exact hcont.aestronglyMeasurable
      · dsimp only [fA]
        rw [norm_mul, norm_exp_I_ofReal, one_mul, norm_mul,
          show ‖((c * (h x : ℂ)) ^ (m + 1) / ((m + 1).factorial : ℂ))‖ =
            (‖c‖ * ‖h x‖) ^ (m + 1) / ((m + 1).factorial : ℝ) by
            rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_natCast]]
        have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ m)
        have hpow_le : (‖c‖ * ‖h x‖) ^ (m + 1) ≤ (‖c‖ * ‖h x‖) * (‖c‖ * M) ^ m := by
          rw [pow_succ']
          have h1 : (‖c‖ * ‖h x‖) ^ m ≤ (‖c‖ * M) ^ m := by gcongr; exact hM_bound x
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc ‖A 1 k k0 / c‖ * ((‖c‖ * ‖h x‖) ^ (m + 1) / ((m + 1).factorial : ℝ))
            ≤ ‖A 1 k k0 / c‖ * (((‖c‖ * ‖h x‖) * (‖c‖ * M) ^ m) / (m.factorial : ℝ)) := by gcongr
          _ = ‖A 1 k k0 / c‖ * ‖c‖ * ((‖c‖ * M) ^ m / (m.factorial : ℝ)) * ‖h x‖ := by ring
    have hint_gD : ∀ m : ℕ, Integrable (gD m) := by
      intro m
      have hdom : Integrable (fun x : Vec2 =>
          ((1 / 2 : ℝ) * ((‖c‖ * M) ^ m / (m.factorial : ℝ))) * ‖quadD x‖) :=
        hquadD_int.norm.const_mul _
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hcont : Continuous (gD m) := by
          refine Continuous.mul ?_ ((continuous_const.mul hquadD_cont).mul ?_)
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))
          · exact ((continuous_const.mul (Complex.continuous_ofReal.comp h.continuous)).pow _).div_const _
        exact hcont.aestronglyMeasurable
      · dsimp only [gD]
        rw [norm_mul, norm_exp_I_ofReal, one_mul, norm_mul, norm_mul,
          show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, norm_div, norm_pow, norm_mul,
          Complex.norm_real, Complex.norm_natCast]
        calc 1 / 2 * ‖quadD x‖ * ((‖c‖ * ‖h x‖) ^ m / (m.factorial : ℝ))
            ≤ 1 / 2 * ‖quadD x‖ * ((‖c‖ * M) ^ m / (m.factorial : ℝ)) := by
              gcongr; exact hM_bound x
          _ = 1 / 2 * ((‖c‖ * M) ^ m / (m.factorial : ℝ)) * ‖quadD x‖ := by ring
    -- Shift gD by 1 (insert 0 at m = 0)
    let gD_shift : ℕ → ℂ := fun m => match m with
      | 0 => 0
      | m + 1 => ∫ x : Vec2, gD m x
    have hsumD_shift : HasSum gD_shift (∫ x : Vec2, limD x) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [gD_shift, Finset.sum_range_one] using hsumD
    -- Match each seriesTerm with (∫ fA m) + gD_shift m via M4 and M3
    have hterm_eq : ∀ m : ℕ,
        seriesTerm h k k0 m (truncKernel A D (m + 1) k k0) =
          (∫ x : Vec2, fA m x) + gD_shift m := by
      intro m
      cases m with
      | zero =>
        have hM4 := (series_term_position_space h k k0 (A 1 k k0) (D 1 k k0)).1
        change seriesTerm h k k0 0 (truncPoly (A 1 k k0) (D 1 k k0)) = _
        rw [hM4]
        dsimp only [gD_shift]
        rw [add_zero]
        unfold heightFT
        rw [← integral_const_mul]
        congr 1; ext x
        dsimp only [fA]
        have hexp : -(I * (inner ℝ (k - k0) x : ℂ)) = I * (inner ℝ (k0 - k) x : ℂ) := by
          rw [inner_sub_left, inner_sub_left]
          push_cast; ring
        rw [hexp]
        field_simp [hc_ne]
        ring
      | succ m =>
        have hM4 := (series_term_position_space h k k0 (A (m + 2) k k0) (D (m + 2) k k0)).2 m
        change seriesTerm h k k0 (m + 1) (truncPoly (A (m + 2) k k0) (D (m + 2) k k0)) = _
        rw [hM4]
        dsimp only [gD_shift]
        rw [← integral_add (hint_fA (m + 1)) (hint_gD m)]
        congr 1; ext x
        dsimp only [fA, gD, quadD]
        have hA_rec : A (m + 2) k k0 = c ^ (m + 1) * A 1 k k0 := hA1 (m + 1) k k0
        have hD_rec : ∀ μ ν : Fin 2, D (m + 2) k k0 μ ν = c ^ m * D 2 k k0 μ ν := by
          intro μ ν
          have hmat := hD2 m k k0
          exact congr_fun (congr_fun hmat μ) ν
        rw [hA_rec]
        have hDsum : (∑ μ, ∑ ν, D (m + 2) k k0 μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) =
            c ^ m * ∑ μ, ∑ ν, D 2 k k0 μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [hD_rec μ ν]
          ring
        rw [hDsum]
        have hfac1 : ((m + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac2 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [mul_pow, mul_pow]
        field_simp [hc_ne, hfac1, hfac2]
        ring
    -- Integrability of limA and limD to merge the final limit integral
    have hint_limA : Integrable limA := by
      have hdom : Integrable (fun x : Vec2 =>
          (‖A 1 k k0 / c‖ * ‖c‖ * Real.exp (‖c‖ * M)) * ‖h x‖) :=
        h.integrable.norm.const_mul _
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hcont : Continuous limA := by
          refine Continuous.mul ?_ (continuous_const.mul ?_)
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))
          · exact (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp h.continuous))).sub continuous_const
        exact hcont.aestronglyMeasurable
      · dsimp only [limA]
        rw [norm_mul, norm_exp_I_ofReal, one_mul, norm_mul]
        have hexp_sub : ‖Complex.exp (c * (h x : ℂ)) - 1‖ ≤ ‖c * (h x : ℂ)‖ * Real.exp ‖c * (h x : ℂ)‖ :=
          norm_exp_sub_one_le_mul_exp (c * (h x : ℂ))
        have h1 : ‖c * (h x : ℂ)‖ ≤ ‖c‖ * M := by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hM_bound x) (norm_nonneg _)
        calc ‖A 1 k k0 / c‖ * ‖Complex.exp (c * (h x : ℂ)) - 1‖
            ≤ ‖A 1 k k0 / c‖ * (‖c * (h x : ℂ)‖ * Real.exp ‖c * (h x : ℂ)‖) := by gcongr
          _ ≤ ‖A 1 k k0 / c‖ * (‖c‖ * ‖h x‖ * Real.exp (‖c‖ * M)) := by
              rw [norm_mul, Complex.norm_real]
              gcongr
              exact hM_bound x
          _ = ‖A 1 k k0 / c‖ * ‖c‖ * Real.exp (‖c‖ * M) * ‖h x‖ := by ring
    have hint_limD : Integrable limD := by
      have hdom : Integrable (fun x : Vec2 =>
          ((1 / 2 : ℝ) * Real.exp (‖c‖ * M)) * ‖quadD x‖) :=
        hquadD_int.norm.const_mul _
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hcont : Continuous limD := by
          refine Continuous.mul ?_ ((continuous_const.mul hquadD_cont).mul ?_)
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp h.continuous))
        exact hcont.aestronglyMeasurable
      · dsimp only [limD]
        rw [norm_mul, norm_exp_I_ofReal, one_mul, norm_mul, norm_mul, Complex.norm_exp]
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
        rw [hhalf]
        have hre : (c * (h x : ℂ)).re ≤ ‖c‖ * M := by
          calc (c * (h x : ℂ)).re ≤ ‖c * (h x : ℂ)‖ := Complex.re_le_norm _
            _ = ‖c‖ * ‖h x‖ := by rw [norm_mul, Complex.norm_real]
            _ ≤ ‖c‖ * M := mul_le_mul_of_nonneg_left (hM_bound x) (norm_nonneg _)
        calc 1 / 2 * ‖quadD x‖ * Real.exp (c * (h x : ℂ)).re
            ≤ 1 / 2 * ‖quadD x‖ * Real.exp (‖c‖ * M) := by gcongr
          _ = 1 / 2 * Real.exp (‖c‖ * M) * ‖quadD x‖ := by ring
    have htotal := hsumA.add hsumD_shift
    have hlim_eq : (∫ x : Vec2, limA x) + (∫ x : Vec2, limD x) = resummedRegular A D qv h k k0 := by
      rw [← integral_add hint_limA hint_limD]
      unfold resummedRegular
      congr 1; ext x
      dsimp only [limA, limD, quadD, c]
      ring
    rw [hlim_eq] at htotal
    simpa only [← hterm_eq] using htotal
  · have h1 := hA0 1 k0
    rw [pow_one] at h1
    rw [h1]
    have hden : 2 * I * qv k0 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hq0
    field_simp [hden]
    ring
