-- Prove2me | solution 1 for FourierNeuralOperator.psi_fno_universal_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T18:07:39.350462+00:00
-- url     : https://prove2.me/submissions/1766612a-ce0f-499a-879c-6b6c24d0fc3c

import Mathlib
import Definitions.hex_21.hex_3a.Def_FourierNeuralOperator_Basic

section
open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem certifiedCoefficients {d : ℕ} (σ : ℝ → ℝ) (hσ : IsActivation σ)
    (B : ℝ) (hB : 0 < B) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Nn : FNO d (Fin 1) (Fin 2 × freqBox d N),
      (∀ v : TorusFun d (Fin 1), MemL2 v → ∀ x y, Nn.eval σ v x = Nn.eval σ v y) ∧
      ∀ v : TorusFun d (Fin 1), MemL2 v → l2Norm v ≤ ENNReal.ofReal B →
        ∀ (k : freqBox d N) (x : Fin d → ℝ),
          |(fourierCoeff v k.1 0).re - Nn.eval σ v x (0, k)| ≤ ε ∧
          |(fourierCoeff v k.1 0).im - Nn.eval σ v x (1, k)| ≤ ε := by
  classical
  have hd : ∃ x, deriv σ x ≠ 0 := by
    by_contra! hz
    have hdiff : Differentiable ℝ σ := hσ.2.2.differentiable (by norm_num)
    exact hσ.1 ⟨Polynomial.C (σ 0), fun x => by
      simpa only [Polynomial.eval_C] using is_const_of_deriv_eq_zero hdiff hz x 0⟩
  have hdd : ∃ x, deriv (deriv σ) x ≠ 0 := by
    by_contra! hz
    have hC : ContDiff ℝ 2 (deriv σ) := hσ.2.2.deriv' 
    have hc := is_const_of_deriv_eq_zero (hC.differentiable (by norm_num)) hz
    let g := fun x => σ x - deriv σ 0 * x
    have hf := hσ.2.2.differentiable (by norm_num)
    have hg (x : ℝ) : HasDerivAt g 0 x := by
      simpa [g, Pi.sub_def, hc x 0] using ((hf x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv σ 0)))
    have hconst := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv)
    refine hσ.1 ⟨Polynomial.C (σ 0) + Polynomial.C (deriv σ 0) * Polynomial.X, fun x => ?_⟩
    have hh := hconst x 0
    simp [g] at hh
    simp
    linarith
  have meanLayer {n : ℕ} (v : TorusFun d (Fin n)) (x : Fin d → ℝ) (i : Fin n) :
      fourierMultiplier 0 (fun _ => 1) v x i = (fourierCoeff v 0 i).re := by
    have hbox : freqBox d 0 = {0} := by
      ext k
      simp [freqBox, funext_iff]
    simp [fourierMultiplier, hbox, Matrix.one_apply, ite_mul, fourierChar, pairing]
  have segment (f g : ℝ → ℝ) (hg : ∀ s, HasDerivAt f (g s) s) :
      ∃ s ∈ Set.Ioo (0:ℝ) 1, f 1 - f 0 = g s := by
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (f := f) (f' := g)
      (show (0:ℝ) < 1 by norm_num) (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => hg s)
    exact ⟨s, hs, by simpa using he.symm⟩
  have mixed (a u v : ℝ) : ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      σ (a+u+v) - σ (a+u) - (σ (a+v) - σ a) =
        deriv (deriv σ) (a+s*u+t*v) * v * u := by
    have lin (b w s : ℝ) : HasDerivAt (fun t : ℝ => b+t*w) w s := by
      simpa using ((hasDerivAt_id s).mul_const w).const_add b
    have D := hσ.2.2.differentiable (by norm_num)
    have D' : Differentiable ℝ (deriv σ) := (hσ.2.2.deriv' : ContDiff ℝ 2 _).differentiable (by norm_num)
    obtain ⟨s,hs,he⟩ := segment (fun z => σ (a+z*u+v) - σ (a+z*u)) _ (fun z =>
      (((D _).hasDerivAt.comp z ((lin a u z).add_const v)).sub
        ((D _).hasDerivAt.comp z (lin a u z))))
    obtain ⟨t,ht,he'⟩ := segment (fun z => deriv σ (a+s*u+z*v)) _
      (fun z => (D' _).hasDerivAt.comp z (lin (a+s*u) v z))
    refine ⟨s,hs,t,ht,?_⟩
    simp only [one_mul, zero_mul, add_zero, Function.comp_apply, Pi.sub_apply] at he he'
    rw [← he']
    linarith only [he]
  obtain ⟨a, ha⟩ := hdd
  have productApprox (M η : ℝ) (hM : 0 < M) (hη : 0 < η) :
      ∃ h : ℝ, 0 < h ∧ ∀ u v : ℝ, |u| ≤ M → |v| ≤ 1 →
        |(σ (a+h*u+h*v) - σ (a+h*u) - (σ (a+h*v) - σ a)) /
          (deriv (deriv σ) a * h^2) - u*v| ≤ η := by
    let C := deriv (deriv σ)
    have hC : Continuous C := ((hσ.2.2.deriv' : ContDiff ℝ 2 _).deriv' (n := 1)).continuous
    have hCa : 0 < |C a| := abs_pos.mpr ha
    obtain ⟨r,hr,H⟩ := (Metric.continuousAt_iff.mp (hC.continuousAt (x := a)))
      (η * |C a| / M) (by positivity)
    let h := r / (2*(M+1))
    have hh : 0 < h := by dsimp [h]; positivity
    refine ⟨h,hh,fun u v hu hv => ?_⟩
    obtain ⟨s,hs,t,ht,E⟩ := mixed a (h*u) (h*v)
    let p := a+s*(h*u)+t*(h*v)
    have rad : dist p a < r := by
      rw [Real.dist_eq]
      change |a+s*(h*u)+t*(h*v)-a| < r
      rw [show a+s*(h*u)+t*(h*v)-a = s*(h*u)+t*(h*v) by ring]
      apply lt_of_le_of_lt (abs_add_le ..)
      simp only [abs_mul, abs_of_pos hh, abs_of_pos hs.1, abs_of_pos ht.1]
      calc
        _ ≤ 1*(h*M)+1*(h*1) := by gcongr <;> first | exact hs.2.le | exact ht.2.le
        _ < r := by dsimp [h]; field_simp; nlinarith
    have err := H rad
    rw [Real.dist_eq] at err
    rw [E]
    change |C p * (h*v) * (h*u) / (C a*h^2) - u*v| ≤ η
    rw [show C p * (h*v) * (h*u) / (C a*h^2) - u*v =
      (C p-C a)*u*v/(C a) by field_simp [show C a ≠ 0 from ha, hh.ne'] <;> ring]
    rw [abs_div, abs_mul, abs_mul, div_le_iff₀ hCa]
    calc
      _ ≤ (η*|C a|/M)*M*1 := by gcongr <;> exact err.le
      _ = _ := by field_simp
  have isolateMode {n : ℕ} (w : TorusFun d (Fin n)) (k : freqBox d N) (j i : Fin n)
      (c : ℂ) (x : Fin d → ℝ) :
      fourierMultiplier N (fun l _ m => if l = k.val ∧ m = j then c else 0) w x i =
        (c * fourierCoeff w k.val j * fourierChar k.val x).re := by
    unfold fourierMultiplier
    congr 1
    rw [Finset.sum_eq_single_of_mem k.val k.property]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro m _ hm
        simp [hm]
    · intro l _ hl
      simp [hl]
  have recover (z : ℂ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
      let e := fourierChar k x
      (z*e).re*e.re + (z*e).im*e.im = z.re ∧
      (z*e).im*e.re - (z*e).re*e.im = z.im := by
    let e := fourierChar k x
    have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hu := Complex.sq_norm e
    rw [he, one_pow, Complex.normSq_apply] at hu
    change (z*e).re*e.re + (z*e).im*e.im = z.re ∧
      (z*e).im*e.re - (z*e).re*e.im = z.im
    simp only [Complex.mul_re, Complex.mul_im]
    constructor
    · linear_combination -z.re * hu
    · linear_combination -z.im * hu
  let μ := torusMeasure d
  letI : IsFiniteMeasure μ :=
    ⟨by change torusMeasure d Set.univ < ⊤
        rw [Measure.restrict_apply_univ]
        exact isCompact_Icc.measure_lt_top⟩
  have coefficientBound (v : TorusFun d (Fin 1)) (hv : MemL2 v)
      (hb : l2Norm v ≤ ENNReal.ofReal B) (k : Fin d → ℤ) :
      ‖fourierCoeff v k 0‖ ≤ ((2*Real.pi)^d)⁻¹ * (μ.real Set.univ + B^2) := by
    have hi : Integrable (fun x => v x 0 ^ 2) μ := (hv 0).integrable_sq
    have hs : ∫ x, v x 0 ^ 2 ∂μ ≤ B^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
        ENNReal.ofReal_pow hB.le]
      have hsq := pow_le_pow_left' hb 2
      unfold l2Norm at hsq
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hsq
      simpa [μ, Fin.sum_univ_one] using hsq
    have hmaj := MeasureTheory.norm_integral_le_of_norm_le
      ((integrable_const (1:ℝ) : Integrable (fun _ => (1:ℝ)) μ).add hi)
      (f := fun x => (v x 0 : ℂ) * fourierChar (-k) x)
      (ae_of_all μ fun x => by
        simp only [norm_mul, fourierChar, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|v x 0| - 1), sq_abs (v x 0)])
    simp only [Pi.add_apply] at hmaj
    rw [integral_add (integrable_const _) hi, integral_const] at hmaj
    unfold fourierCoeff
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change ‖∫ x, (v x 0 : ℂ) * fourierChar (-k) x ∂μ‖ ≤ _
    exact (by simpa using hmaj : _ ≤ μ.real Set.univ + ∫ x, v x 0 ^ 2 ∂μ).trans
      (add_le_add_right hs _)
  let V := (2 * Real.pi)^d
  have hV : 0 < V := by dsimp [V]; positivity
  have volumeBox : μ.real Set.univ = V := by
    simp [μ, Measure.real, torusBox, V, Real.volume_Icc_pi_toReal
      (show (0 : Fin d → ℝ) ≤ (fun _ => 2 * Real.pi) from fun _ => Real.two_pi_pos.le)]
  let avg (f : (Fin d → ℝ) → ℝ) := V⁻¹ * ∫ x, f x ∂μ
  have zeroCoeff {ι : Type} (w : TorusFun d ι) (i : ι) :
      fourierCoeff w 0 i = (avg (fun x => w x i) : ℂ) := by
    simp [fourierCoeff, fourierChar, pairing, avg, V, μ, integral_complex_ofReal]
  have avgBound (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) (b η : ℝ)
      (he : ∀ x, |f x - b| ≤ η) : |avg f - b| ≤ η := by
    have hi : Integrable f μ := ContinuousOn.integrableOn_compact isCompact_Icc hf.continuousOn
    have h := norm_integral_le_of_norm_le (integrable_const (μ := μ) η)
      (f := fun x => f x - b) (ae_of_all μ he)
    rw [integral_sub hi (integrable_const b), integral_const, integral_const,
      volumeBox, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul] at h
    change |V⁻¹ * _ - b| ≤ η
    rw [show V⁻¹ * (∫ x, f x ∂μ) - b = V⁻¹ * ((∫ x, f x ∂μ) - V*b) by
      field_simp <;> ring, abs_mul, abs_of_pos (inv_pos.mpr hV)]
    calc
      _ ≤ V⁻¹ * (V * η) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hV.le)
      _ = η := by field_simp
  let M := V⁻¹ * (μ.real Set.univ + B^2) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨h,hh,hprod⟩ := productApprox M (ε/4) hM (by positivity)
  let prodApp (u t : ℝ) := (σ (a+h*u+h*t) - σ (a+h*u) - (σ (a+h*t) - σ a)) /
    (deriv (deriv σ) a * h^2)
  let component (z : ℂ) (k : Fin d → ℤ) (x : Fin d → ℝ) :=
    let e := fourierChar k x
    prodApp (z*e).re e.re + prodApp (z*e).im e.im
  have demod (z : ℂ) (hz : ‖z‖ ≤ M) (k : Fin d → ℤ) :
      |avg (component z k) - z.re| ≤ ε/2 := by
    have cont : Continuous (fourierChar k) := by unfold fourierChar pairing; fun_prop
    apply avgBound
    · have hσc := hσ.2.2.continuous
      dsimp only [component, prodApp]
      fun_prop
    intro x
    let e := fourierChar k x
    have hn : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hze : ‖z * e‖ ≤ M := by rwa [norm_mul, hn, mul_one]
    have A := hprod (z*e).re e.re ((Complex.abs_re_le_norm _).trans hze)
      ((Complex.abs_re_le_norm _).trans hn.le)
    have C := hprod (z*e).im e.im ((Complex.abs_im_le_norm _).trans hze)
      ((Complex.abs_im_le_norm _).trans hn.le)
    have reconstruction := (recover z k x).1
    change |prodApp (z*e).re e.re + prodApp (z*e).im e.im - z.re| ≤ _
    rw [← reconstruction]
    change |prodApp (z*e).re e.re + prodApp (z*e).im e.im -
      ((z*e).re*e.re + (z*e).im*e.im)| ≤ _
    rw [show ∀ A B C D : ℝ, A+B-(C+D) = (A-C)+(B-D) by intros <;> ring]
    exact (abs_add_le ..).trans ((add_le_add A C).trans (by linarith))
  have twoLayers {n : ℕ} (j₀ : Fin n) (k : Fin n → freqBox d N)
      (c : Fin n → ℂ) (b₁ : TorusFun d (Fin n)) (hc : ∀ i, Continuous (fun x => b₁ x i))
      (b₂ : Fin n → ℝ) (mix : Matrix (Fin n) (Fin n) ℝ)
      (Q : Matrix (Fin 2 × freqBox d N) (Fin n) ℝ) :
      ∃ A : FNO d (Fin 1) (Fin 2 × freqBox d N),
        ∀ v x, A.eval σ v x = Q.mulVec (fun i => σ (b₂ i +
          ∑ j, mix i j * avg (fun y => σ (b₁ y j +
            (c j * fourierCoeff v (k j).val 0 * fourierChar (k j).val y).re)))) := by
    let P₁ (l : Fin d → ℤ) (i j : Fin n) : ℂ :=
      if l = (k i).val ∧ j = j₀ then c i else 0
    let P₂ (l : Fin d → ℤ) (i j : Fin n) : ℂ := if l = 0 then mix i j else 0
    let A : FNO d (Fin 1) (Fin 2 × freqBox d N) := {
      lift := n, depth := 2, modes := N, R := fun _ _ => 1, Q := Q, W := 0,
      b := fun l => if l = 0 then b₁ else fun _ => b₂,
      P := fun l => if l = 0 then P₁ else P₂
      b_memL2 := by
        intro l
        split_ifs
        · intro i
          exact (memLp_two_iff_integrable_sq (hc i).aestronglyMeasurable).2
            (((hc i).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
        · exact fun i => (memLp_const (μ := μ) (b₂ i)) }
    refine ⟨A, fun v x => ?_⟩
    let w : TorusFun d (Fin n) := fun y => A.R.mulVec (v y)
    have liftEq (y) (j : Fin n) : w y j = v y 0 := by
      simp [w, A, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    let u := A.layer σ 0 w
    have hu (y) (i : Fin n) : u y i = σ (b₁ y i +
        (c i * fourierCoeff v (k i).val 0 * fourierChar (k i).val y).re) := by
      have hrow : fourierMultiplier N P₁ w y i =
          fourierMultiplier N (fun l _ j => if l = (k i).val ∧ j = j₀ then c i else 0) w y i := rfl
      have hcoef : fourierCoeff w (k i).val j₀ = fourierCoeff v (k i).val 0 := by
        simp only [fourierCoeff, liftEq]
      change σ ((0 : Matrix (Fin n) (Fin n) ℝ).mulVec (w y) i + b₁ y i +
        fourierMultiplier N P₁ w y i) = _
      rw [hrow, isolateMode, hcoef]
      simp
    have hk₀ : (0 : Fin d → ℤ) ∈ freqBox d N := by simp [freqBox]
    have hav (i : Fin n) : fourierMultiplier N P₂ u x i =
        ∑ j, mix i j * avg (fun y => u y j) := by
      unfold fourierMultiplier
      rw [Finset.sum_eq_single_of_mem 0 hk₀]
      · simp [P₂, zeroCoeff, fourierChar, pairing, Complex.re_sum]
      · intro l _ hl
        simp [P₂, hl]
    change Q.mulVec (A.layer σ 1 u x) = _
    congr 1
    funext i
    simp [FNO.layer, A, hav, hu]
  obtain ⟨a₁, ha₁⟩ := hd
  have scalarApprox (B η : ℝ) (hB : 0 < B) (hη : 0 < η) :
      ∃ h : ℝ, 0 < h ∧ ∀ t : ℝ, |t| ≤ B →
        |(σ (a₁ + h*t) - σ a₁) / (h * deriv σ a₁) - t| ≤ η := by
    let D := deriv σ a₁
    have hD : 0 < |D| := abs_pos.mpr ha₁
    have hdif := ((hσ.2.2.differentiable (by norm_num)) a₁).hasDerivAt
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (hdif.isLittleO.bound (show 0 < η * |D| / B by positivity))
    let h := r / (2 * B)
    have hh : 0 < h := by dsimp [h]; positivity
    refine ⟨h, hh, fun t ht => ?_⟩
    have hrad : h * B < r := by dsimp [h]; field_simp; nlinarith
    have hdist : dist (a₁ + h*t) a₁ < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hh.le) hrad
    have hb := hball hdist
    simp only [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul] at hb
    change |(σ (a₁ + h*t) - σ a₁) / (h * D) - t| ≤ η
    rw [div_sub' (mul_ne_zero hh.ne' ha₁), abs_div, abs_mul, abs_of_pos hh,
      div_le_iff₀ (mul_pos hh hD)]
    calc
      _ = |σ (a₁ + h*t) - σ a₁ - h*t*D| := by dsimp [D]; ring_nf
      _ ≤ η * |D| / B * |h*t| := hb
      _ ≤ η * |D| / B * (h*B) := by
        rw [abs_mul, abs_of_pos hh]; gcongr
      _ = _ := by field_simp <;> ring
  let Out := Fin 2 × freqBox d N
  let phase (p : Out) : ℂ := if p.1 = 0 then 1 else -Complex.I
  let rot (s : Fin 2) : ℂ := if s = 0 then 1 else -Complex.I
  let Idx := Out × Fin 2 × Fin 4
  let idx := Fintype.equivFin Idx
  let freq (j : Idx) := j.1.2
  let bias (j : Idx) (x : Fin d → ℝ) : ℝ :=
    if j.2.2 = 0 ∨ j.2.2 = 2 then
      a + h * (rot j.2.1 * fourierChar (freq j).val x).re else a
  let coeff (j : Idx) : ℂ := if j.2.2 = 0 ∨ j.2.2 = 1 then
    (h : ℂ) * rot j.2.1 * phase j.1 else 0
  let channel (v : TorusFun d (Fin 1)) (j : Idx) (x : Fin d → ℝ) :=
    σ (bias j x + (coeff j * fourierCoeff v (freq j).val 0 * fourierChar (freq j).val x).re)
  have hbias (j : Idx) : Continuous (bias j) := by
    unfold bias
    split_ifs
    · unfold fourierChar pairing
      fun_prop
    · exact continuous_const
  have hch (v : TorusFun d (Fin 1)) (j : Idx) : Continuous (channel v j) := by
    apply hσ.2.2.continuous.comp
    change Continuous (fun x => bias j x + _)
    have hb := hbias j
    have hc : Continuous (fourierChar (freq j).val) := by unfold fourierChar pairing; fun_prop
    fun_prop
  let den := deriv (deriv σ) a * h^2
  let diff (f : Fin 4 → ℝ) := (f 0 - f 1 - (f 2 - f 3)) / den
  have prodChannels (v : TorusFun d (Fin 1)) (p : Out) (s : Fin 2) (x : Fin d → ℝ) :
      diff (fun t => channel v (p,s,t) x) =
        prodApp (rot s * (phase p * fourierCoeff v p.2.val 0 * fourierChar p.2.val x)).re
          (rot s * fourierChar p.2.val x).re := by
    let r := rot s
    let q := phase p
    let z := fourierCoeff v p.2.val 0
    let e := fourierChar p.2.val x
    let t := h * (r * e).re
    let u := h * (r * (q * z * e)).re
    have scale : (((h : ℂ) * r * q) * z * e).re = u := by
      simp only [u, mul_assoc, Complex.re_ofReal_mul]
    have az : ((0 : ℂ) * z * e).re = 0 := by simp
    let m := (((h : ℂ) * r * q) * z * e).re
    let b := ((0 : ℂ) * z * e).re
    change (σ (a+t+m) - σ (a+m) - (σ (a+t+b) - σ (a+b))) / den =
      (σ (a+u+t) - σ (a+u) - (σ (a+t) - σ a)) / den
    dsimp only [m, b]
    rw [scale, az, add_zero, add_zero, add_right_comm a t u]
  have both (v : TorusFun d (Fin 1)) (p : Out) (x : Fin d → ℝ) :
      diff (fun t => channel v (p,0,t) x) + diff (fun t => channel v (p,1,t) x) =
        component (phase p * fourierCoeff v p.2.val 0) p.2.val x := by
    simp [prodChannels, rot, component, Complex.mul_re]
  have avgDiff (f : Fin 4 → (Fin d → ℝ) → ℝ) (hf : ∀ t, Continuous (f t)) :
      avg (fun x => diff (fun t => f t x)) = diff (fun t => avg (f t)) := by
    have hi (t) : Integrable (f t) μ := (hf t).continuousOn.integrableOn_compact isCompact_Icc
    have h01 : Integrable (fun x => f 0 x - f 1 x) μ := (hi 0).sub (hi 1)
    have h23 : Integrable (fun x => f 2 x - f 3 x) μ := (hi 2).sub (hi 3)
    simp only [diff, avg, div_eq_mul_inv, integral_mul_const,
      integral_sub h01 h23,
      integral_sub (hi 0) (hi 1), integral_sub (hi 2) (hi 3)]
    ring
  let value (v : TorusFun d (Fin 1)) (p : Out) :=
    diff (fun t => avg (channel v (p,0,t))) + diff (fun t => avg (channel v (p,1,t)))
  have valueEq (v : TorusFun d (Fin 1)) (p : Out) :
      value v p = avg (component (phase p * fourierCoeff v p.2.val 0) p.2.val) := by
    have hi (s : Fin 2) : Integrable (fun x => diff (fun t => channel v (p,s,t) x)) μ := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply Continuous.continuousOn
      unfold diff
      fun_prop (disch := apply hch)
    unfold value
    rw [← avgDiff (fun t => channel v (p,0,t)) (fun _ => hch _ _),
      ← avgDiff (fun t => channel v (p,1,t)) (fun _ => hch _ _)]
    simp only [avg, ← mul_add, ← integral_add (hi 0) (hi 1), both]
  obtain ⟨δ,hδ,hid⟩ := scalarApprox (M + ε) (ε/2) (by positivity) (by positivity)
  let n := Fintype.card Idx
  have hz : (0 : Fin d → ℤ) ∈ freqBox d N := by simp [freqBox]
  let start : Idx := ((0,⟨0,hz⟩),0,0)
  letI : Nonempty (Fin n) := ⟨idx start⟩
  let pick (j : Idx) (l : Fin n) : ℝ := if l = idx j then 1 else 0
  have select (j : Idx) (f : Fin n → ℝ) :
      ∑ l, pick j l * f l = f (idx j) := by simp [pick, ite_mul]
  let row (p : Out) (l : Fin n) :=
    diff (fun t => pick (p,0,t) l) + diff (fun t => pick (p,1,t) l)
  have rowEval (p : Out) (f : Fin n → ℝ) : ∑ l, row p l * f l =
      diff (fun t => f (idx (p,0,t))) + diff (fun t => f (idx (p,1,t))) := by
    simp only [row, diff, div_eq_inv_mul, add_mul, sub_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, select]
  let mix (i l : Fin n) := if (idx.symm i).2.2 = 0 then δ * row (idx.symm i).1 l else 0
  let gain := (δ * deriv σ a₁)⁻¹
  let Q (p : Out) (l : Fin n) := gain * (pick (p,0,0) l - pick (p,0,1) l)
  obtain ⟨A, hA⟩ := twoLayers (idx start) (fun i => freq (idx.symm i))
    (fun i => coeff (idx.symm i)) (fun x i => bias (idx.symm i) x)
    (fun i => hbias _) (fun _ => a₁) mix Q
  have output (v : TorusFun d (Fin 1)) (x : Fin d → ℝ) (p : Out) :
      A.eval σ v x p = (σ (a₁ + δ * value v p) - σ a₁) / (δ * deriv σ a₁) := by
    rw [hA]
    change (∑ i, Q p i * σ (a₁ + ∑ l, mix i l * avg (channel v (idx.symm l)))) = _
    simp only [Q, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, select]
    simp [mix, rowEval, ← Finset.mul_sum, mul_assoc, gain, value, div_eq_inv_mul]
  refine ⟨A, fun v _ x y => funext (fun p => (output v x p).trans (output v y p).symm), ?_⟩
  intro v hv hb k x
  have estimate (p : Out) :
      |(phase p * fourierCoeff v p.2.val 0).re - A.eval σ v x p| ≤ ε := by
    let z := phase p * fourierCoeff v p.2.val 0
    have hp : ‖phase p‖ = 1 := by unfold phase; split_ifs <;> simp
    have hzM : ‖z‖ ≤ M := by
      dsimp [z]
      rw [norm_mul, hp, one_mul]
      exact (coefficientBound v hv hb _).trans (by dsimp [M,V]; linarith)
    have he : |value v p - z.re| ≤ ε/2 := by rw [valueEq]; exact demod z hzM _
    have hvM : |value v p| ≤ M + ε := by
      have htri := abs_add_le (value v p - z.re) z.re
      rw [sub_add_cancel] at htri
      linarith [(Complex.abs_re_le_norm z).trans hzM]
    have he' := hid _ hvM
    rw [output, abs_sub_comm]
    change |(σ (a₁ + δ * value v p) - σ a₁) / (δ * deriv σ a₁) - z.re| ≤ ε
    exact (abs_sub_le _ (value v p) _).trans ((add_le_add he' he).trans (by linarith))
  constructor
  · simpa [phase] using estimate (0,k)
  · simpa [phase, Complex.mul_re] using estimate (1,k)

end FourierNeuralOperator


open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem certifiedInverseDFT {d : ℕ} (σ : ℝ → ℝ) (hσ : IsActivation σ)
    (B : ℝ) (hB : 0 < B) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Nn : FNO d (Fin 2 × freqBox d N) (Fin 1),
      ∀ v : TorusFun d (Fin 1), IsTrigPoly N v → l2Norm v ≤ ENNReal.ofReal B →
        l2Norm (v - Nn.eval σ (fun _ p =>
          if p.1 = 0 then (fourierCoeff v p.2.1 0).re else (fourierCoeff v p.2.1 0).im))
          ≤ ENNReal.ofReal ε := by
  classical
  by_cases h : B ≤ ε
  · refine ⟨{ lift := 0, depth := 0, modes := 0, R := 0, Q := 0, W := 0, b := 0, P := 0, b_memL2 := fun _ i => Fin.elim0 i }, ?_⟩
    intro v hv hb
    simpa [FNO.eval, Matrix.mulVec, dotProduct, Pi.sub_def] using hb.trans (ENNReal.ofReal_le_ofReal h)
  by_cases hN : N = 0
  · subst N
    have hbox : freqBox d 0 = {0} := by
      ext k
      simp [freqBox, funext_iff]
    let k₀ : freqBox d 0 := ⟨0, by simp [hbox]⟩
    let net : FNO d (Fin 2 × freqBox d 0) (Fin 1) :=
      { lift := 1, depth := 0, modes := 0, R := fun _ j => if j = (0,k₀) then 1 else 0,
        Q := 1, W := 0, b := 0, P := 0, b_memL2 := fun l => Fin.elim0 l }
    refine ⟨net, ?_⟩
    intro v hv hb
    obtain ⟨c, hc⟩ := hv 0
    have hval (x : Fin d → ℝ) : v x 0 = (c 0).re := by
      have := congrArg Complex.re (hc x)
      simpa [hbox, fourierChar, pairing] using this
    have hvol : (volume (torusBox d)).toReal = (2 * Real.pi)^d := by
      simp [torusBox, Real.volume_Icc_pi_toReal (show (0 : Fin d → ℝ) ≤ (fun _ => 2 * Real.pi) from fun _ => Real.two_pi_pos.le)]
    have hcoeff : fourierCoeff v 0 0 = ((c 0).re : ℂ) := by
      simp [fourierCoeff, fourierChar, pairing, hval, Measure.real, hvol, Complex.real_smul]
    have heval (x : Fin d → ℝ) (i : Fin 1) :
        net.eval σ (fun _ (p : Fin 2 × freqBox d 0) => if p.1 = 0 then (fourierCoeff v p.2.1 0).re else (fourierCoeff v p.2.1 0).im) x i = v x i := by
      rw [Subsingleton.elim i 0]
      simp [net, FNO.eval, Matrix.mulVec, dotProduct, ite_mul, k₀, hcoeff, hval]
      rw [Finset.sum_eq_single (0, k₀)]
      · simp [k₀, hcoeff]
      · intro j _ hj
        simp [show j ≠ (0, ⟨0, by simp [hbox]⟩) from hj]
      · simp
    simp [l2Norm, Pi.sub_apply, heval]
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have intMode (l : ℤ) : (∫ x in Set.Icc (0 : ℝ) T,
      Complex.exp ((l : ℂ) * Complex.I * x)) = if l = 0 then (T : ℂ) else 0 := by
    rw [← setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hT.le]
    by_cases hl : l = 0
    · simp [hl]
    · rw [if_neg hl, integral_exp_mul_complex (mul_ne_zero
          (by exact_mod_cast hl) Complex.I_ne_zero)]
      have hx : (l : ℂ) * Complex.I * (T : ℂ) = l * (2 * Real.pi * Complex.I) := by
        dsimp [T]; push_cast; ring
      simp [hx, Complex.exp_int_mul_two_pi_mul_I]
  have boxMeasure : torusMeasure d = Measure.pi (fun _ : Fin d =>
      (volume : Measure ℝ).restrict (Set.Icc 0 T)) := by
    change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict
      (Set.Icc (0 : Fin d → ℝ) (fun _ => T)) = _
    rw [← Set.pi_univ_Icc, Measure.restrict_pi_pi]
    rfl
  have intChar (k : Fin d → ℤ) : (∫ x in torusBox d, fourierChar k x) =
      if k = 0 then (T : ℂ)^d else 0 := by
    have hx (x : Fin d → ℝ) : fourierChar k x =
        ∏ j, Complex.exp ((k j : ℂ) * Complex.I * x j) := by
      unfold fourierChar pairing
      push_cast
      rw [Finset.sum_mul, Complex.exp_sum]
      congr 1
      funext j
      congr 1
      ring
    simp_rw [hx]
    change (∫ x, _ ∂torusMeasure d) = _
    rw [boxMeasure, MeasureTheory.integral_fin_nat_prod_eq_prod
      (fun j (x : ℝ) => Complex.exp ((k j : ℂ) * Complex.I * x))]
    simp_rw [intMode]
    split_ifs with hk
    · simp [hk]
    · obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by simpa [funext_iff] using hk
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  have ortho (k l : Fin d → ℤ) : (((T^d)⁻¹ : ℝ) : ℂ) *
      (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
        if k = l then 1 else 0 := by
    have hx (x) : fourierChar k x * fourierChar (-l) x = fourierChar (k-l) x := by
      unfold fourierChar pairing
      rw [← Complex.exp_add, ← add_mul]
      congr 2
      push_cast
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp
      ring
    simp_rw [hx]
    rw [intChar]
    by_cases heq : k = l
    · simp [heq, hT.ne']
    · simp [heq, sub_ne_zero.mpr heq]
  have charCont (k : Fin d → ℤ) : Continuous (fourierChar k) := by
    unfold fourierChar pairing
    fun_prop
  have inversion (v : TorusFun d (Fin 1)) (hv : IsTrigPoly N v) :
      fourierProj N v = v := by
    funext x i
    obtain ⟨c, hc⟩ := hv i
    have coeff (l : Fin d → ℤ) (hl : l ∈ freqBox d N) : fourierCoeff v l i = c l := by
      unfold fourierCoeff
      simp_rw [hc, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
        rw [Finset.mul_sum]
        change (∑ k ∈ freqBox d N, (((T^d)⁻¹ : ℝ) : ℂ) * (c k * _)) = _
        simp_rw [mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (c _), ortho]
        simp [hl, mul_ite]
      · intro k _
        exact ((continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc)
    unfold fourierProj
    rw [Finset.sum_congr rfl (fun k hk => by rw [coeff k hk]), ← hc]
    rfl
  have hdd : ∃ x, deriv (deriv σ) x ≠ 0 := by
    by_contra! hz
    have hC : ContDiff ℝ 2 (deriv σ) := hσ.2.2.deriv' 
    have hc := is_const_of_deriv_eq_zero (hC.differentiable (by norm_num)) hz
    let g := fun x => σ x - deriv σ 0 * x
    have hf := hσ.2.2.differentiable (by norm_num)
    have hg (x : ℝ) : HasDerivAt g 0 x := by
      simpa [g, Pi.sub_def, hc x 0] using ((hf x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv σ 0)))
    have hconst := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv)
    refine hσ.1 ⟨Polynomial.C (σ 0) + Polynomial.C (deriv σ 0) * Polynomial.X, fun x => ?_⟩
    have hh := hconst x 0
    simp [g] at hh
    simp
    linarith
  have segment (f g : ℝ → ℝ) (hg : ∀ s, HasDerivAt f (g s) s) :
      ∃ s ∈ Set.Ioo (0:ℝ) 1, f 1 - f 0 = g s := by
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (f := f) (f' := g)
      (show (0:ℝ) < 1 by norm_num) (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => hg s)
    exact ⟨s, hs, by simpa using he.symm⟩
  have mixed (a u v : ℝ) : ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      σ (a+u+v) - σ (a+u) - (σ (a+v) - σ a) =
        deriv (deriv σ) (a+s*u+t*v) * v * u := by
    have lin (b w s : ℝ) : HasDerivAt (fun t : ℝ => b+t*w) w s := by
      simpa using ((hasDerivAt_id s).mul_const w).const_add b
    have D := hσ.2.2.differentiable (by norm_num)
    have D' : Differentiable ℝ (deriv σ) := (hσ.2.2.deriv' : ContDiff ℝ 2 _).differentiable (by norm_num)
    obtain ⟨s,hs,he⟩ := segment (fun z => σ (a+z*u+v) - σ (a+z*u)) _ (fun z =>
      (((D _).hasDerivAt.comp z ((lin a u z).add_const v)).sub
        ((D _).hasDerivAt.comp z (lin a u z))))
    obtain ⟨t,ht,he'⟩ := segment (fun z => deriv σ (a+s*u+z*v)) _
      (fun z => (D' _).hasDerivAt.comp z (lin (a+s*u) v z))
    refine ⟨s,hs,t,ht,?_⟩
    simp only [one_mul, zero_mul, add_zero, Function.comp_apply, Pi.sub_apply] at he he'
    rw [← he']
    linarith only [he]
  obtain ⟨a, ha⟩ := hdd
  have productApprox (M η : ℝ) (hM : 0 < M) (hη : 0 < η) :
      ∃ h : ℝ, 0 < h ∧ ∀ u v : ℝ, |u| ≤ M → |v| ≤ 1 →
        |(σ (a+h*u+h*v) - σ (a+h*u) - (σ (a+h*v) - σ a)) /
          (deriv (deriv σ) a * h^2) - u*v| ≤ η := by
    let C := deriv (deriv σ)
    have hC : Continuous C := ((hσ.2.2.deriv' : ContDiff ℝ 2 _).deriv' : ContDiff ℝ 1 _).continuous
    have hCa : 0 < |C a| := abs_pos.mpr ha
    obtain ⟨r,hr,H⟩ := (Metric.continuousAt_iff.mp (hC.continuousAt (x := a)))
      (η * |C a| / M) (by positivity)
    let h := r / (2*(M+1))
    have hh : 0 < h := by dsimp [h]; positivity
    refine ⟨h,hh,fun u v hu hv => ?_⟩
    obtain ⟨s,hs,t,ht,E⟩ := mixed a (h*u) (h*v)
    let p := a+s*(h*u)+t*(h*v)
    have rad : dist p a < r := by
      rw [Real.dist_eq]
      change |a+s*(h*u)+t*(h*v)-a| < r
      rw [show a+s*(h*u)+t*(h*v)-a = s*(h*u)+t*(h*v) by ring]
      apply lt_of_le_of_lt (abs_add_le ..)
      simp only [abs_mul, abs_of_pos hh, abs_of_pos hs.1, abs_of_pos ht.1]
      calc
        _ ≤ 1*(h*M)+1*(h*1) := by gcongr <;> first | exact hs.2.le | exact ht.2.le
        _ < r := by dsimp [h]; field_simp; nlinarith
    have err := H rad
    rw [Real.dist_eq] at err
    rw [E]
    change |C p * (h*v) * (h*u) / (C a*h^2) - u*v| ≤ η
    rw [show C p * (h*v) * (h*u) / (C a*h^2) - u*v =
      (C p-C a)*u*v/(C a) by field_simp [show C a ≠ 0 from ha, hh.ne'] <;> ring]
    rw [abs_div, abs_mul, abs_mul, div_le_iff₀ hCa]
    calc
      _ ≤ (η*|C a|/M)*M*1 := by gcongr <;> exact err.le
      _ = _ := by field_simp
  let μ := torusMeasure d
  letI : IsFiniteMeasure μ :=
    ⟨by change torusMeasure d Set.univ < ⊤
        rw [Measure.restrict_apply_univ]
        exact isCompact_Icc.measure_lt_top⟩
  have coefficientBound (v : TorusFun d (Fin 1)) (hv : MemL2 v)
      (hb : l2Norm v ≤ ENNReal.ofReal B) (k : Fin d → ℤ) :
      ‖fourierCoeff v k 0‖ ≤ ((2*Real.pi)^d)⁻¹ * (μ.real Set.univ + B^2) := by
    have hi : Integrable (fun x => v x 0 ^ 2) μ := (hv 0).integrable_sq
    have hs : ∫ x, v x 0 ^ 2 ∂μ ≤ B^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
        ENNReal.ofReal_pow hB.le]
      have hsq := pow_le_pow_left' hb 2
      unfold l2Norm at hsq
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hsq
      simpa [μ, Fin.sum_univ_one] using hsq
    have hmaj := MeasureTheory.norm_integral_le_of_norm_le
      ((integrable_const (1:ℝ) : Integrable (fun _ => (1:ℝ)) μ).add hi)
      (f := fun x => (v x 0 : ℂ) * fourierChar (-k) x)
      (ae_of_all μ fun x => by
        simp only [norm_mul, fourierChar, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|v x 0| - 1), sq_abs (v x 0)])
    simp only [Pi.add_apply] at hmaj
    rw [integral_add (integrable_const _) hi, integral_const] at hmaj
    unfold fourierCoeff
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change ‖∫ x, (v x 0 : ℂ) * fourierChar (-k) x ∂μ‖ ≤ _
    exact (by simpa using hmaj : _ ≤ μ.real Set.univ + ∫ x, v x 0 ^ 2 ∂μ).trans
      (add_le_add_right hs _)
  let I := Fin 2 × freqBox d N
  let C := deriv (deriv σ) a
  let mode (j : I) (x : Fin d → ℝ) := if j.1 = 0 then
    (fourierChar j.2.1 x).re else -(fourierChar j.2.1 x).im
  have modeCont (j : I) : Continuous (mode j) := by
    unfold mode
    split_ifs
    · exact Complex.continuous_re.comp (charCont _)
    · exact (Complex.continuous_im.comp (charCont _)).neg
  have modeBound (j : I) (x) : |mode j x| ≤ 1 := by
    have he : ‖fourierChar j.2.1 x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    unfold mode
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans he.le
    · rw [abs_neg]
      exact (Complex.abs_im_le_norm _).trans he.le
  let M := ((2*Real.pi)^d)⁻¹ * (μ.real Set.univ + B^2) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let V := μ.real Set.univ
  let δ := ε / (V+1)
  let η := δ / (Fintype.card I + 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h, hh, happ⟩ := productApprox M η hM hη
  let J := I × Fin 4
  let e := Fintype.equivFin J
  let weight (s : Fin 4) : ℝ := if s = 0 ∨ s = 1 then h else 0
  let bias (j : J) (x : Fin d → ℝ) :=
    a + (if j.2 = 0 ∨ j.2 = 2 then h * mode j.1 x else 0)
  let sign (s : Fin 4) : ℝ := if s = 0 ∨ s = 3 then 1 else -1
  let R : Matrix (Fin (Fintype.card J)) I ℝ := fun l i =>
    if i = (e.symm l).1 then weight (e.symm l).2 else 0
  let Q : Matrix (Fin 1) (Fin (Fintype.card J)) ℝ := fun _ l =>
    sign (e.symm l).2 / (C*h^2)
  let net : FNO d I (Fin 1) := {
    lift := Fintype.card J, depth := 1, modes := 0, R := R, Q := Q, W := fun _ => 1
    b := fun _ x l => bias (e.symm l) x, P := 0
    b_memL2 := by
      intro _ l
      have hc : Continuous (bias (e.symm l)) := by
        unfold bias
        split_ifs
        · exact continuous_const.add (continuous_const.mul (modeCont _))
        · exact continuous_const
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
        ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc) }
  refine ⟨net, ?_⟩
  intro v hv hb
  let u (j : I) := if j.1 = 0 then (fourierCoeff v j.2.1 0).re else (fourierCoeff v j.2.1 0).im
  have hvL : MemL2 v := by
    intro i
    obtain ⟨c,hc⟩ := hv i
    have cont : Continuous (fun x => v x i) := by
      have eq : (fun x => v x i) = fun x => (∑ k ∈ freqBox d N, c k * fourierChar k x).re :=
        funext fun x => congrArg Complex.re (hc x)
      rw [eq]
      exact Complex.continuous_re.comp (continuous_finsetSum _ fun k _ => continuous_const.mul (charCont k))
    exact (memLp_two_iff_integrable_sq cont.aestronglyMeasurable).2
      ((cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hu (j : I) : |u j| ≤ M := by
    have bound := coefficientBound v hvL hb j.2.1
    dsimp [M]
    unfold u
    split_ifs
    · linarith [Complex.abs_re_le_norm (fourierCoeff v j.2.1 0)]
    · linarith [Complex.abs_im_le_norm (fourierCoeff v j.2.1 0)]
  let prod (j : I) (x : Fin d → ℝ) :=
    (σ (a+h*u j+h*mode j x) - σ (a+h*u j) - (σ (a+h*mode j x) - σ a)) / (C*h^2)
  have fourTerms (b t z D : ℝ) :
      (∑ s : Fin 4, (if s = 0 ∨ s = 3 then (1:ℝ) else -1) / D *
        σ ((if s = 0 ∨ s = 1 then t else 0) + (b + if s = 0 ∨ s = 2 then z else 0))) =
      (σ (b+t+z) - σ (b+t) - (σ (b+z) - σ b)) / D := by
    simp [Fin.sum_univ_succ, add_comm, add_left_comm, add_assoc]
    <;> ring
  have eval (x) : net.eval σ (fun _ => u) x 0 = ∑ j, prod j x := by
    let w : TorusFun d (Fin (Fintype.card J)) := fun _ => R.mulVec u
    have layer (l) : net.layer σ 0 w x l =
        σ (weight (e.symm l).2 * u (e.symm l).1 + bias (e.symm l) x) := by
      change σ ((1 : Matrix _ _ ℝ).mulVec (R.mulVec u) l + _ +
        fourierMultiplier 0 0 w x l) = _
      rw [Matrix.one_mulVec]
      have hz : fourierMultiplier 0 0 w x l = 0 := by
        simp only [fourierMultiplier, Pi.zero_apply, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, Complex.zero_re]
      rw [hz, add_zero]
      change σ (R.mulVec u l + bias (e.symm l) x) = _
      simp [R, Matrix.mulVec, dotProduct, ite_mul]
      rw [Finset.sum_eq_single (e.symm l).1]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    change Q.mulVec (net.layer σ 0 w x) 0 = _
    unfold Matrix.mulVec dotProduct
    simp_rw [layer]
    rw [← e.sum_comp]
    change (∑ j : I × Fin 4, _) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [Q, Equiv.symm_apply_apply, weight, bias, sign, prod, ite_mul, zero_mul]
      using fourTerms a (h*u j) (h*mode j x) (C*h^2)
  have series (x) : v x 0 = ∑ j : I, u j * mode j x := by
    rw [← congrFun (congrFun (inversion v hv) x) 0]
    unfold fourierProj
    change _ = ∑ j : Fin 2 × freqBox d N, _
    rw [Fintype.sum_prod_type]
    simp [u, mode, Fin.sum_univ_succ, Complex.re_sum, Complex.mul_re,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [Finset.sum_attach _ (fun k => (fourierCoeff v k 0).re * (fourierChar k x).re),
      Finset.sum_attach _ (fun k => (fourierCoeff v k 0).im * (fourierChar k x).im),
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have pointwise (x) : |v x 0 - net.eval σ (fun _ => u) x 0| ≤ δ := by
    rw [eval, series, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : I, η := Finset.sum_le_sum fun j _ => by
        rw [abs_sub_comm]; exact happ _ _ (hu j) (modeBound j x)
      _ = (Fintype.card I : ℝ) * η := by simp
      _ ≤ δ := by
        dsimp [η]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  let diff := v - net.eval σ (fun _ => u)
  change l2Norm diff ≤ _
  have hsquare : ∫⁻ x, ∑ i, ENNReal.ofReal (diff x i ^ 2) ∂μ ≤ ENNReal.ofReal (ε^2) := by
    calc
      _ ≤ ∫⁻ _x, ENNReal.ofReal (δ^2) ∂μ := lintegral_mono fun x => by
        rw [Fin.sum_univ_one]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = |diff x 0|^2 := (sq_abs _).symm
          _ ≤ δ^2 := pow_le_pow_left₀ (abs_nonneg _) (pointwise x) 2
      _ = ENNReal.ofReal (δ^2*V) := by
        rw [lintegral_const, ENNReal.ofReal_mul (sq_nonneg _)]
        simp [V, Measure.real, measure_ne_top]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [δ]
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg V] : V ≤ (V+1)^2) (sq_nonneg ε)
  have hfinal := ENNReal.rpow_le_rpow hsquare (by norm_num : (0:ℝ) ≤ 1/2)
  rw [ENNReal.ofReal_pow hε.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hfinal
  simpa [l2Norm, μ] using hfinal

end FourierNeuralOperator


section
open MeasureTheory Set FourierNeuralOperator
open scoped Pointwise

namespace AetherFourier
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable def representative {d : ℕ} (t : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  (2*Real.pi) • ((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val)

theorem representative_coe {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, x i ∈ Ioc (0:ℝ) 1) :
    representative (fun i => (x i : UnitAddCircle)) = (2*Real.pi) • x := by
  unfold representative
  congr 1
  funext i
  change ((AddCircle.equivIoc 1 0 (x i : UnitAddCircle)).val) = x i
  apply AddCircle.equivIoc_coe_of_mem
  simpa using hx i

theorem char_scale {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) = fourierChar k ((2*Real.pi) • x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, div_one,
    fourierChar,pairing,Complex.ofReal_sum,Finset.sum_mul,← Complex.exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat,Complex.ofReal_one,div_one]
  ring

theorem integral_transport {d : ℕ} (F : (Fin d → ℝ) → ℂ) :
    ∫ t : UnitAddTorus (Fin d), F (representative t) =
      ((((2*Real.pi)^d)⁻¹:ℝ):ℂ) * ∫ x in torusBox d, F x := by
  let U : Set (Fin d → ℝ) := Icc 0 1
  let V : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc (0:ℝ) 1}
  have P : 0 < 2*Real.pi := by positivity
  have ea : V =ᵐ[volume] U := by
    have ev : V = Set.univ.pi (fun _ : Fin d => Ioc (0:ℝ) 1) := by ext y; simp [V]
    rw [ev, volume_pi]
    simpa only [U,Pi.zero_apply,Pi.one_apply] using
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
        (f := (0:Fin d → ℝ)) (g := (1:Fin d → ℝ)))
  have he : (2*Real.pi) • U = torusBox d := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ P.ne']
    change ((∀ i, 0 ≤ (2*Real.pi)⁻¹ * x i) ∧ ∀ i, (2*Real.pi)⁻¹*x i ≤ 1) ↔
      ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 2*Real.pi)
    simp only [← div_eq_inv_mul,le_div_iff₀ P,zero_mul,div_le_one P]
  rw [UnitAddTorus.integral_preimage (fun t : UnitAddTorus (Fin d) => F (representative t)) (0 : Fin d → ℝ)]
  simp only [Pi.zero_apply,zero_add]
  change ∫ x in V, F (representative (fun i => (x i:UnitAddCircle))) = _
  calc
    _ = ∫ x in V, F ((2*Real.pi) • x) := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
      intro x hx
      exact congrArg F (representative_coe x hx)
    _ = ∫ x in U, F ((2*Real.pi) • x) := by rw [Measure.restrict_congr_set ea]
    _ = _ := by
      rw [Measure.setIntegral_comp_smul volume F U P.ne',he]
      simp [Module.finrank_pi,abs_of_pos (inv_pos.mpr (pow_pos P _)),Algebra.smul_def]

theorem coeff_transport {d : ℕ} {ι : Type} (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) :
    UnitAddTorus.mFourierCoeff (fun t => (v (representative t) i : ℂ)) k =
       fourierCoeff v k i := by
  unfold UnitAddTorus.mFourierCoeff FourierNeuralOperator.fourierCoeff
  rw [← integral_transport (fun x => (v x i : ℂ)*fourierChar (-k) x)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let x := (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val
  have h : (fun i => (x i : UnitAddCircle)) = t :=
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
  change (UnitAddTorus.mFourier (-k) t) * _ = _ * _
  rw [← h, char_scale]
  rw [h]
  exact mul_comm _ _
end AetherFourier
end

open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem certifiedProjection {d : ℕ} {ι : Type} [Fintype ι]
    (σ : ℝ → ℝ) (hσ : IsActivation σ) (s' : ℝ) (hs' : 0 ≤ s') (N : ℕ)
    (m : ℕ) (hm : s' < m) (hσm : ContDiff ℝ m σ)
    (K : Set (TorusFun d ι)) (hK : IsSobolevCompact s' K) (ε : ℝ) (hε : 0 < ε) :
    ∃ Nn : FNO d ι ι, Nn.depth = 1 ∧
      (∀ v, MemSobolev s' v → MemSobolev s' (Nn.eval σ v)) ∧
      ∀ v ∈ K, sobolevNorm s' (fourierProj N v - Nn.eval σ v) ≤ ENNReal.ofReal ε := by
  classical
  have hd : ∃ x, deriv σ x ≠ 0 := by
    by_contra! hz
    have hdiff : Differentiable ℝ σ := hσ.2.2.differentiable (by norm_num)
    exact hσ.1 ⟨Polynomial.C (σ 0), fun x => by
      simpa only [Polynomial.eval_C] using is_const_of_deriv_eq_zero hdiff hz x 0⟩
  have hmult {n : ℕ} (v : TorusFun d (Fin n)) :
      fourierMultiplier N (fun _ => 1) v = fourierProj N v := by
    ext x i
    simp [fourierMultiplier, fourierProj, Matrix.one_apply, ite_mul]
  by_cases he : K = ∅
  · refine ⟨{ lift := 0, depth := 1, modes := N, R := 0, Q := 0, W := 0,
              b := 0, P := 0, b_memL2 := fun _ i => Fin.elim0 i }, rfl, ?_, ?_⟩
    · intro v hv
      constructor
      · intro i
        simpa [FNO.eval, Matrix.mulVec, dotProduct] using
          (MemLp.zero (ε := ℝ) (μ := torusMeasure d) (p := 2))
      · simp [FNO.eval, Matrix.mulVec, dotProduct, sobolevNorm, fourierCoeff]
    · simp [he]
  · obtain ⟨a, ha⟩ := hd
    have realize (h : ℝ) : ∃ A : FNO d ι ι, A.depth = 1 ∧
        ∀ v x i, A.eval σ v x i =
          (σ (a + h * fourierProj N v x i) - σ a) / (h * deriv σ a) := by
      let n := Fintype.card ι
      let e : ι ≃ Fin n := Fintype.equivFin ι
      let R : Matrix (Fin (n+1)) ι ℝ := fun j i =>
        Fin.cases 0 (fun l => if e i = l then 1 else 0) j
      let c := (h * deriv σ a)⁻¹
      let Q : Matrix ι (Fin (n+1)) ℝ := fun i j =>
        Fin.cases (-c) (fun l => if l = e i then c else 0) j
      letI : IsFiniteMeasure (torusMeasure d) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
      let A : FNO d ι ι := {
        lift := n+1, depth := 1, modes := N, R := R, Q := Q,
        W := 0, b := fun _ _ _ => a, P := fun _ _ => (h : ℂ) • 1,
        b_memL2 := fun _ _ => memLp_const a }
      have lift0 (v : TorusFun d ι) (x) : R.mulVec (v x) 0 = 0 := by
        simp [R, Matrix.mulVec, dotProduct]
      have lifts (v : TorusFun d ι) (x) (l : Fin n) :
          R.mulVec (v x) l.succ = v x (e.symm l) := by
        simp [R, Matrix.mulVec, dotProduct, ← Equiv.eq_symm_apply, ite_mul]
      have spec (w : TorusFun d (Fin (n+1))) (x) (j) :
          fourierMultiplier N (fun _ => (h : ℂ) • 1) w x j =
            h * fourierProj N w x j := by
        simp [fourierMultiplier, fourierProj, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, ite_mul, mul_assoc, ← Finset.mul_sum]
      refine ⟨A, rfl, fun v x i => ?_⟩
      let w : TorusFun d (Fin (n+1)) := fun y => R.mulVec (v y)
      have hz : fourierProj N w x 0 = 0 := by
        simp [fourierProj, fourierCoeff, w, lift0]
      have hi : fourierProj N w x (e i).succ = fourierProj N v x i := by
        simp [fourierProj, fourierCoeff, w, lifts]
      have layer (j : Fin (n+1)) : A.layer σ 0 w x j = σ (a + h * fourierProj N w x j) := by
        change σ ((0 : Matrix _ _ ℝ).mulVec (w x) j + a +
          fourierMultiplier N (fun _ => (h : ℂ) • 1) w x j) = _
        rw [spec]
        simp
      change Q.mulVec ((A.layer σ 0 w) x) i = _
      simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ite_mul,
        layer, hz, hi, div_eq_mul_inv, c]
      <;> ring
    have projSmooth (v : TorusFun d ι) (i : ι) :
        ContDiff ℝ m (fun x => fourierProj N v x i) := by
      unfold fourierProj fourierChar pairing
      apply Complex.reCLM.contDiff.comp
      have coeSmooth : ContDiff ℝ m ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      fun_prop
    have outputSmooth (h : ℝ) (v : TorusFun d ι) (i : ι) :
        ContDiff ℝ m (fun x => (σ (a + h * fourierProj N v x i) - σ a) /
          (h * deriv σ a)) := by
      exact ((hσm.comp (contDiff_const.add (contDiff_const.mul (projSmooth v i)))).sub
        contDiff_const).div_const _
    have outputL2 (h : ℝ) (v : TorusFun d ι) : MemL2 (fun x i =>
        (σ (a + h * fourierProj N v x i) - σ a) / (h * deriv σ a)) := by
      intro i
      have hc := (outputSmooth h v i).continuous
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
        ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    have scalarApprox (B η : ℝ) (hB : 0 < B) (hη : 0 < η) :
        ∃ h : ℝ, 0 < h ∧ ∀ t : ℝ, |t| ≤ B →
          |(σ (a + h*t) - σ a) / (h * deriv σ a) - t| ≤ η := by
      let D := deriv σ a
      have hD : 0 < |D| := abs_pos.mpr ha
      have hdif := ((hσ.2.2.differentiable (by norm_num)) a).hasDerivAt
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
        (hdif.isLittleO.bound (show 0 < η * |D| / B by positivity))
      let h := r / (2 * B)
      have hh : 0 < h := by dsimp [h]; positivity
      refine ⟨h, hh, fun t ht => ?_⟩
      have hrad : h * B < r := by dsimp [h]; field_simp; nlinarith
      have hdist : dist (a + h*t) a < r := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hh.le) hrad
      have hb := hball hdist
      simp only [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul] at hb
      change |(σ (a + h*t) - σ a) / (h * D) - t| ≤ η
      rw [div_sub' (mul_ne_zero hh.ne' ha), abs_div, abs_mul, abs_of_pos hh,
        div_le_iff₀ (mul_pos hh hD)]
      calc
        _ = |σ (a + h*t) - σ a - h*t*D| := by dsimp [D]; ring_nf
        _ ≤ η * |D| / B * |h*t| := hb
        _ ≤ η * |D| / B * (h*B) := by
          rw [abs_mul, abs_of_pos hh]; gcongr
        _ = _ := by field_simp <;> ring
    have coeffBound (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) :
        ENNReal.ofReal ((2 * Real.pi)^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^s')) *
          (‖fourierCoeff v k i‖₊ : ENNReal)^2 ≤ (sobolevNorm s' v)^2 := by
      unfold sobolevNorm
      have sq (z : ENNReal) : (z ^ ((1 : ℝ)/2))^2 = z := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [sq]
      apply le_trans _ (ENNReal.le_tsum k)
      exact mul_le_mul' (le_refl _) (Finset.single_le_sum (f := fun j =>
        (‖fourierCoeff v k j‖₊ : ENNReal)^2) (fun j _ => bot_le) (Finset.mem_univ i))
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := by dsimp [T]; positivity
    have intMode (l : ℤ) : (∫ x in Set.Icc (0 : ℝ) T,
        Complex.exp ((l : ℂ) * Complex.I * x)) = if l = 0 then (T : ℂ) else 0 := by
      rw [← setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le hT.le]
      by_cases hl : l = 0
      · simp [hl]
      · rw [if_neg hl, integral_exp_mul_complex (mul_ne_zero
            (by exact_mod_cast hl) Complex.I_ne_zero)]
        have hx : (l : ℂ) * Complex.I * (T : ℂ) = l * (2 * Real.pi * Complex.I) := by
          dsimp [T]; push_cast; ring
        simp [hx, Complex.exp_int_mul_two_pi_mul_I]
    have boxMeasure : torusMeasure d = Measure.pi (fun _ : Fin d =>
        (volume : Measure ℝ).restrict (Set.Icc 0 T)) := by
      change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict
        (Set.Icc (0 : Fin d → ℝ) (fun _ => T)) = _
      rw [← Set.pi_univ_Icc, Measure.restrict_pi_pi]
      rfl
    have intChar (k : Fin d → ℤ) : (∫ x in torusBox d, fourierChar k x) =
        if k = 0 then (T : ℂ)^d else 0 := by
      have hx (x : Fin d → ℝ) : fourierChar k x =
          ∏ j, Complex.exp ((k j : ℂ) * Complex.I * x j) := by
        unfold fourierChar pairing
        push_cast
        rw [Finset.sum_mul, Complex.exp_sum]
        congr 1
        funext j
        congr 1
        ring
      simp_rw [hx]
      change (∫ x, _ ∂torusMeasure d) = _
      rw [boxMeasure, MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun j (x : ℝ) => Complex.exp ((k j : ℂ) * Complex.I * x))]
      simp_rw [intMode]
      split_ifs with hk
      · simp [hk]
      · obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by simpa [funext_iff] using hk
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    have ortho (k l : Fin d → ℤ) : (((T^d)⁻¹ : ℝ) : ℂ) *
        (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
          if k = l then 1 else 0 := by
      have hx (x) : fourierChar k x * fourierChar (-l) x = fourierChar (k-l) x := by
        unfold fourierChar pairing
        rw [← Complex.exp_add, ← add_mul]
        congr 2
        push_cast
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp
        ring
      simp_rw [hx]
      rw [intChar]
      by_cases heq : k = l
      · simp [heq, hT.ne']
      · simp [heq, sub_ne_zero.mpr heq]
    have periodicIntegral {p : ℕ} (j : Fin (p+1))
        (f : (Fin (p+1) → ℝ) → ℂ) (hf : ContDiff ℝ 1 f)
        (hface : ∀ y, f (j.insertNth T y) = f (j.insertNth 0 y)) :
        (∫ x in torusBox (p+1), fderiv ℝ f x (Pi.single j 1)) = 0 := by
      let F (i : Fin (p+1)) := if i = j then f else fun _ => (0 : ℂ)
      let D (i : Fin (p+1)) (x : Fin (p+1) → ℝ) :=
        if i = j then fderiv ℝ f x else 0
      have hc (i) : Continuous (F i) := by
        by_cases hi : i = j
        · simpa only [F, if_pos hi] using hf.continuous
        · simpa only [F, if_neg hi] using (continuous_const (y := (0 : ℂ)) : Continuous (fun _ : Fin (p+1) → ℝ => (0 : ℂ)))
      have hd' (i x) : HasFDerivAt (F i) (D i x) x := by
        by_cases hi : i = j
        · simpa [F,D,hi] using (hf.differentiable (by simp) x).hasFDerivAt
        · simpa only [F,D,if_neg hi] using (hasFDerivAt_const (0 : ℂ) x (𝕜 := ℝ))
      have hs (x) : (∑ i, D i x (Pi.single i 1)) = fderiv ℝ f x (Pi.single j 1) := by
        rw [Finset.sum_eq_single j] <;> simp_all [D]
      have H := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
        (0 : Fin (p+1) → ℝ) (fun _ => T) (fun _ => hT.le) F D ∅
        Set.countable_empty (fun i => (hc i).continuousOn) (fun x _ i => hd' i x)
        (by simp_rw [hs]; exact ((hf.continuous_fderiv (by simp)).clm_apply
              continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
      simp_rw [hs] at H
      refine H.trans (Finset.sum_eq_zero fun i _ => ?_)
      by_cases hi : i = j
      · subst i
        simp [F,hface]
      · simp [F,hi]
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
      inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
    have parsevalBox (v : TorusFun d ι) (i : ι)
        (f : UnitAddTorus (Fin d) → ℂ)
        (hf : MemLp f 2 volume)
        (heq : f =ᵐ[volume] fun t => (v (AetherFourier.representative t) i : ℂ)) :
        HasSum (fun k => ‖fourierCoeff v k i‖ ^ 2) (∫ t, ‖f t‖^2) := by
      let g := hf.toLp f
      have hg : (⇑g) =ᵐ[volume] f := hf.coeFn_toLp
      have hc (k) : UnitAddTorus.mFourierCoeff g k = fourierCoeff v k i := by
        rw [← AetherFourier.coeff_transport]
        apply integral_congr_ae
        filter_upwards [hg.trans heq] with t ht
        rw [ht]
      have h := UnitAddTorus.hasSum_sq_mFourierCoeff g
      simp_rw [hc] at h
      convert h using 1
      apply integral_congr_ae
      filter_upwards [hg] with t ht
      rw [ht]
    have weightBound (k : Fin d → ℤ) :
        1 + (∑ j, (k j : ℝ)^2)^s' ≤
          2 + (d : ℝ)^((m : ℝ)-1) * ∑ j, ((k j : ℝ)^2)^m := by
      let q (j : Fin d) := (k j : ℝ)^2
      have hq (j) : 0 ≤ q j := sq_nonneg _
      have h1 : 1 ≤ (m : ℝ) := by
        exact_mod_cast (show 1 ≤ m by
          by_contra! H
          have : m = 0 := by omega
          simp [this] at hm
          linarith)
      have hpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := q) h1
        (fun j _ => hq j)
      simp only [Finset.card_univ,Fintype.card_fin,Real.rpow_natCast] at hpow
      change 1 + (∑ j, q j)^s' ≤ 2 + _
      by_cases hsum : 1 ≤ ∑ j, q j
      · have h := Real.rpow_le_rpow_of_exponent_le hsum hm.le
        rw [Real.rpow_natCast] at h
        linarith
      · have h := Real.rpow_le_one (Finset.sum_nonneg fun j _ => hq j) (le_of_not_ge hsum) hs'
        have hn : 0 ≤ (d : ℝ)^((m : ℝ)-1) * ∑ j, ((k j : ℝ)^2)^m := by positivity
        linarith
    have parsevalContinuous (v : TorusFun d ι) (i : ι) (hv : Continuous (fun x => v x i)) :
        HasSum (fun k => ‖fourierCoeff v k i‖ ^ 2)
          (∫ t, ‖(v (AetherFourier.representative t) i : ℂ)‖^2) := by
      apply parsevalBox v i _ _ Filter.EventuallyEq.rfl
      obtain ⟨C,hC⟩ := (isCompact_Icc (α := Fin d → ℝ) (a := 0) (b := fun _ => T)).bddAbove_image
        (Complex.continuous_ofReal.comp hv).norm.continuousOn
      have hrep : Measurable (@AetherFourier.representative d) :=
        (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).measurable).const_smul (2*Real.pi)
      apply MemLp.of_bound ((Complex.continuous_ofReal.comp hv).measurable.comp hrep).aestronglyMeasurable C
      apply Filter.Eventually.of_forall
      intro t
      apply hC
      apply Set.mem_image_of_mem
      let z := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t
      change 0 ≤ T • z.val ∧ T • z.val ≤ fun _ => T
      constructor
      · intro j
        exact mul_nonneg hT.le (z.property j).1.le
      · intro j
        exact mul_le_of_le_one_right hT.le (by simpa using (z.property j).2)
    have charFace {p : ℕ} (j : Fin (p+1)) (k : Fin (p+1) → ℤ) (y : Fin p → ℝ) :
        fourierChar k (j.insertNth T y) = fourierChar k (j.insertNth 0 y) := by
      unfold fourierChar pairing
      rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove (fun i => (k i : ℝ) * j.insertNth (α := fun _ => ℝ) 0 y i) j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add,
        Complex.ofReal_add,add_mul,Complex.exp_add]
      have h : (((k j : ℝ) * T : ℝ) : ℂ) * Complex.I = k j * (2 * Real.pi * Complex.I) := by
        dsimp [T]; push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have charDeriv {p : ℕ} (k : Fin p → ℤ) (j : Fin p) (x : Fin p → ℝ) :
        fderiv ℝ (fourierChar k) x (Pi.single j 1) =
          fourierChar k x * (k j : ℂ) * Complex.I := by
      let L : (Fin p → ℝ) →L[ℝ] ℝ := ∑ i, (k i : ℝ) • ContinuousLinearMap.proj i
      have hL (z) : L z = pairing k z := by simp [L,pairing,ContinuousLinearMap.sum_apply]
      have h := ((Complex.ofRealCLM.hasFDerivAt.comp x L.hasFDerivAt).mul_const Complex.I)
      have h' := ((Complex.hasDerivAt_exp ((L x : ℂ)*Complex.I)).hasFDerivAt.restrictScalars ℝ).comp x h
      have E : fourierChar k = fun z => Complex.exp ((L z : ℂ) * Complex.I) := by
        funext z; rw [hL]; rfl
      rw [E]
      refine (congrArg (fun l : (Fin p → ℝ) →L[ℝ] ℂ => l (Pi.single j 1)) h'.fderiv).trans ?_
      simp [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.sum_apply, Pi.single_apply,
        mul_ite, ite_mul]
      <;> ring
    have coeffDiff {p : ℕ} (j : Fin (p+1)) (k : Fin (p+1) → ℤ)
        (f : (Fin (p+1) → ℝ) → ℂ) (hf : ContDiff ℝ 1 f)
        (hface : ∀ y, f (j.insertNth T y) = f (j.insertNth 0 y)) :
        (∫ x in torusBox (p+1), fderiv ℝ f x (Pi.single j 1) * fourierChar (-k) x) =
          ((k j : ℂ) * Complex.I) * ∫ x in torusBox (p+1), f x * fourierChar (-k) x := by
      let e := fourierChar (-k)
      have he' : ContDiff ℝ 1 e := by
        unfold e fourierChar pairing
        have coeSmooth : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
        fun_prop
      have hp := periodicIntegral j (fun x => f x * e x) (hf.mul he') (fun y => by
        rw [hface y, show e (j.insertNth T y) = e (j.insertNth 0 y) from charFace j (-k) y])
      have heD (x) := charDeriv (-k) j x
      let c := (k j : ℂ) * Complex.I
      have hprod (x) : fderiv ℝ (fun y => f y * e y) x (Pi.single j 1) =
          fderiv ℝ f x (Pi.single j 1) * e x - c * (f x * e x) := by
        rw [fderiv_fun_mul (hf.differentiable (by simp) x) (he'.differentiable (by simp) x)]
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
        change f x * fderiv ℝ (fourierChar (-k)) x _ + _ = _
        rw [heD]
        simp [e,c]
        ring
      have hA : Continuous (fun x => fderiv ℝ f x (Pi.single j 1) * e x) :=
        ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul he'.continuous
      have hB : Continuous (fun x => c * (f x * e x)) :=
        continuous_const.mul (hf.continuous.mul he'.continuous)
      simp_rw [hprod] at hp
      unfold torusBox at hp
      rw [integral_sub (hA.continuousOn.integrableOn_compact isCompact_Icc)
        (hB.continuousOn.integrableOn_compact isCompact_Icc), integral_const_mul] at hp
      exact sub_eq_zero.mp hp
    let D {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :=
      fderiv ℝ f x (Pi.single j 1)
    have iterCoeff {p : ℕ} (j : Fin (p+1)) (r : ℕ)
        (f : (Fin (p+1) → ℝ) → ℝ) (hf : ContDiff ℝ r f)
        (hper : ∀ x, f (x + Pi.single j T) = f x) :
        let g := (D j)^[r] f
        Continuous g ∧ ∀ k : Fin (p+1) → ℤ,
          (∫ x in torusBox (p+1), (g x : ℂ) * fourierChar (-k) x) =
            ((k j : ℂ) * Complex.I)^r *
              ∫ x in torusBox (p+1), (f x : ℂ) * fourierChar (-k) x := by
      induction r generalizing f with
      | zero => exact ⟨hf.continuous,fun k => by simp⟩
      | succ r ih =>
        let u : Fin (p+1) → ℝ := Pi.single j 1
        let Df := fun x => fderiv ℝ f x u
        have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
        have hs : ContDiff ℝ r Df :=
          (hf.fderiv_right (by simp)).clm_apply contDiff_const
        have hD (x) : Df (x + Pi.single j T) = Df x := by
          unfold Df
          rw [← fderiv_comp_add_right, show (fun x => f (x + Pi.single j T)) = f from funext hper]
        obtain ⟨hg,hgk⟩ := ih Df hs hD
        simp only [Function.iterate_succ_apply]
        refine ⟨hg,fun k => ?_⟩
        change (∫ x in torusBox (p+1), (((D j)^[r] Df x : ℝ) : ℂ) * _) = _
        have hfce (y : Fin p → ℝ) :
            f (j.insertNth T y) = f (j.insertNth 0 y) := by
          convert hper (j.insertNth 0 y) using 2
          apply funext
          rw [Fin.forall_iff_succAbove j]
          simp [Pi.single_apply]
        have h := coeffDiff j k (fun x => (f x : ℂ)) (Complex.ofRealCLM.contDiff.comp h1)
          (fun y => congrArg Complex.ofReal (hfce y))
        have hd (x) : fderiv ℝ (fun z => (f z : ℂ)) x u = (Df x : ℂ) := by
          exact congrArg (fun L : (Fin (p+1) → ℝ) →L[ℝ] ℂ => L u)
            ((Complex.ofRealCLM.hasFDerivAt.comp x (h1.differentiable (by simp) x).hasFDerivAt).fderiv)
        change (∫ x in torusBox (p+1), fderiv ℝ (fun z => (f z : ℂ)) x u * _) = _ at h
        simp_rw [hd] at h
        rw [hgk, h, pow_succ]; ring
    have hstep {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (hf : ContDiff ℝ m f)
        (hper : ∀ x, f (x + Pi.single j T) = f x) :
        let g := (D j)^[m] f
        Continuous g ∧ ∀ k : Fin p → ℤ,
          (∫ x in torusBox p, (g x : ℂ) * fourierChar (-k) x) =
            ((k j : ℂ) * Complex.I)^m *
              ∫ x in torusBox p, (f x : ℂ) * fourierChar (-k) x := by
      cases p with
      | zero => exact Fin.elim0 j
      | succ p => exact iterCoeff j m f hf hper
    have directionSum (v : TorusFun d ι) (i : ι) (j : Fin d) (hv : ContDiff ℝ m (fun x => v x i))
        (hp : ∀ j x, v (x + Pi.single j T) i = v x i) :
        HasSum (fun k : Fin d → ℤ => ((k j : ℝ)^2)^m * ‖fourierCoeff v k i‖^2)
          (∫ t, ‖(((D j)^[m] (fun x => v x i) (AetherFourier.representative t) : ℝ) : ℂ)‖^2) := by
      let g := (D j)^[m] (fun x => v x i)
      obtain ⟨hg,hkg⟩ := hstep j _ hv (hp j)
      let w : TorusFun d ι := fun x _ => g x
      have hc (k) : fourierCoeff w k i = ((k j : ℂ)*Complex.I)^m * fourierCoeff v k i := by
        unfold fourierCoeff
        change _ * (∫ x in torusBox d, (((D j)^[m] (fun x => v x i) x : ℝ) : ℂ) * _) = _
        rw [hkg]
        ring
      apply (parsevalContinuous w i hg).congr_fun
      intro k
      rw [hc]
      have hsq (t : ℝ) : (|t|^m)^2 = (t^2)^m := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
      simp [norm_mul, norm_pow, mul_pow, hsq]
    have smoothSummable (v : TorusFun d ι) (i : ι) (hv : ContDiff ℝ m (fun x => v x i))
        (hp : ∀ j x, v (x + Pi.single j T) i = v x i) :
        Summable (fun k => (1 + (∑ j, (k j : ℝ)^2)^s') * ‖fourierCoeff v k i‖^2) := by
      let A (k : Fin d → ℤ) := ‖fourierCoeff v k i‖^2
      have h0 : Summable A := (parsevalContinuous v i hv.continuous).summable
      have hj (j : Fin d) : Summable (fun k : Fin d → ℤ => ((k j : ℝ)^2)^m * A k) :=
        (directionSum v i j hv hp).summable
      apply Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_right (weightBound k) (sq_nonneg _))
      have hfin := summable_sum (s := Finset.univ) (fun j _ => hj j)
      apply ((h0.mul_left 2).add (hfin.mul_left ((d : ℝ)^((m : ℝ)-1)))).congr
      intro k
      rw [← Finset.sum_mul]
      dsimp [A]
      ring
    have smoothMem (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i) : MemSobolev s' v := by
      constructor
      · intro i
        have hc := (hv i).continuous
        exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
          ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      let W (k : Fin d → ℤ) := 1 + (∑ j, (k j : ℝ)^2)^s'
      let S (k : Fin d → ℤ) := T^d / 2 * W k * ∑ i, ‖fourierCoeff v k i‖^2
      have hW (k) : 0 ≤ W k := by dsimp [W]; positivity
      have hsum : Summable S := by
        have H := summable_sum (s := Finset.univ) (fun i _ => smoothSummable v i (hv i) (hp i))
        apply (H.mul_left (T^d / 2)).congr
        intro k
        simp [S,W,Finset.mul_sum,mul_assoc]
      have hnon (k) : 0 ≤ S k := by dsimp [S]; positivity
      have hterm (k) : ENNReal.ofReal (T^d / 2 * W k) *
          ∑ i, (‖fourierCoeff v k i‖₊ : ENNReal)^2 = ENNReal.ofReal (S k) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (hW k)), ENNReal.ofReal_sum_of_nonneg
          (fun i _ => sq_nonneg _)]
        simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] <;> rfl
      unfold sobolevNorm
      change (∑' k, ENNReal.ofReal (T^d / 2 * W k) * _) ^ ((1 : ℝ)/2) < ⊤
      simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hnon hsum]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have projPeriodic (j : Fin d) (x : Fin d → ℝ) (v : TorusFun d ι) (i : ι) :
        fourierProj N v (x + Pi.single j T) i = fourierProj N v x i := by
      have H (k : Fin d → ℤ) : fourierChar k (x + Pi.single j T) = fourierChar k x := by
        unfold fourierChar pairing
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add,
          add_mul, Complex.exp_add]
        have hs : (∑ l, (k l : ℝ) * (Pi.single j T : Fin d → ℝ) l) = k j * T := by
          simp [Pi.single_apply, mul_ite]
        rw [hs]
        have h : (((k j : ℝ) * T : ℝ) : ℂ) * Complex.I = k j * (2 * Real.pi * Complex.I) := by
          dsimp [T]; push_cast; ring
        rw [h,Complex.exp_int_mul_two_pi_mul_I,mul_one]
      unfold fourierProj
      simp_rw [H]
    have outputMem (h : ℝ) (v : TorusFun d ι) : MemSobolev s' (fun x i =>
        (σ (a + h * fourierProj N v x i) - σ a) / (h * deriv σ a)) :=
      smoothMem _ (outputSmooth h v) (fun i j x => by rw [projPeriodic])
    letI : IsFiniteMeasure (torusMeasure d) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    have coeffSub (v w : TorusFun d ι) (hv : MemL2 v) (hw : MemL2 w) (k) (i) :
        fourierCoeff (v-w) k i = fourierCoeff v k i - fourierCoeff w k i := by
      have hc : Continuous (fourierChar (-k)) := by unfold fourierChar pairing; fun_prop
      have hi (u : TorusFun d ι) (hu : MemL2 u) : Integrable
          (fun x => (u x i : ℂ) * fourierChar (-k) x) (torusMeasure d) :=
        ((hu i).integrable (by norm_num)).ofReal.mul_bdd hc.aestronglyMeasurable
          (c := 1) (ae_of_all _ fun x => by simp [fourierChar,Complex.norm_exp_ofReal_mul_I])
      unfold fourierCoeff
      simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul]
      rw [integral_sub (hi v hv) (hi w hw),mul_sub]
    let C := ↥(freqBox d N) → ι → ℂ
    let c : TorusFun d ι → C := fun v k i => fourierCoeff v k.val i
    have compactCoeffs : IsCompact (c '' K) := by
      apply isCompact_iff_isSeqCompact.2
      intro u hu
      choose v hv hc using hu
      obtain ⟨w,hw,φ,hφ,hlim⟩ := hK.2 v hv
      refine ⟨c w,⟨w,hw,rfl⟩,φ,hφ,?_⟩
      apply tendsto_pi_nhds.2
      intro k
      apply tendsto_pi_nhds.2
      intro i
      apply Metric.tendsto_nhds.2
      intro δ hδ
      let W := T^d / 2 * (1 + (∑ j, (k.val j : ℝ)^2)^s')
      have hW : 0 < W := by dsimp [W]; positivity
      have H := hlim.eventually_lt_const (show (0 : ENNReal) < ENNReal.ofReal (Real.sqrt W * δ)
        from ENNReal.ofReal_pos.mpr (mul_pos (Real.sqrt_pos.2 hW) hδ))
      filter_upwards [H] with n hn
      rw [Function.comp_apply, ← hc (φ n), dist_eq_norm]
      change ‖fourierCoeff (v (φ n)) k.val i - fourierCoeff w k.val i‖ < δ
      rw [← coeffSub _ _ (hK.1 _ (hv _)).1 (hK.1 _ hw).1]
      let z := fourierCoeff (v (φ n) - w) k.val i
      change ‖z‖ < δ
      have hh := (coeffBound (v (φ n)-w) k.val i).trans_lt (show _ ^ (2:ℕ) < ENNReal.ofReal (Real.sqrt W * δ)^2 by
        simpa only [ENNReal.rpow_natCast] using ENNReal.rpow_lt_rpow hn (show 0 < ((2:ℕ):ℝ) by norm_num))
      change ENNReal.ofReal W * (‖z‖₊ : ENNReal)^2 < _ at hh
      rw [show (‖z‖₊ : ENNReal) = ENNReal.ofReal ‖z‖ from (ofReal_norm z).symm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hW.le,
        ← ENNReal.ofReal_pow (mul_pos (Real.sqrt_pos.2 hW) hδ).le] at hh
      have h := ENNReal.ofReal_lt_ofReal_iff'.mp hh
      rw [mul_pow, Real.sq_sqrt hW.le] at h
      have hs := lt_of_mul_lt_mul_left h.1 hW.le
      nlinarith [norm_nonneg z]
    let poly (z : C) (x : Fin d → ℝ) (i : ι) :=
      (∑ k : ↥(freqBox d N), z k i * fourierChar k.val x).re
    have poly_eq (v : TorusFun d ι) (x i) : poly (c v) x i = fourierProj N v x i := by
      unfold poly c fourierProj
      exact congrArg Complex.re (Finset.sum_coe_sort (freqBox d N) (fun k => fourierCoeff v k i * fourierChar k x))
    have polySmooth (i : ι) : ContDiff ℝ ⊤ (fun y : C × (Fin d → ℝ) => poly y.1 y.2 i) := by
      unfold poly fourierChar pairing
      apply Complex.reCLM.contDiff.comp
      have coeSmooth : ContDiff ℝ ⊤ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      fun_prop
    let err (h : ℝ) (z : C) (x : Fin d → ℝ) (i : ι) :=
      poly z x i - (σ (a + h * poly z x i) - σ a) / (h * deriv σ a)
    have gradError (h : ℝ) (hh : h ≠ 0) (z : C) (x u : Fin d → ℝ) (i : ι) :
        fderiv ℝ (fun y => err h z y i) x u =
          (1 - deriv σ (a+h*poly z x i) / deriv σ a) * fderiv ℝ (fun y => poly z y i) x u := by
      let f := fun y => poly z y i
      have hf : DifferentiableAt ℝ f x :=
        ((polySmooth i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
      have hσ' := ((hσ.2.2.differentiable (by norm_num)) (a + h * f x)).hasDerivAt
      have hinner := ((hf.hasFDerivAt.const_mul h).const_add a)
      have hout := ((hσ'.comp_hasFDerivAt x hinner).sub_const (σ a)).mul_const (h * deriv σ a)⁻¹
      have hd := (hf.hasFDerivAt.sub hout).fderiv
      simp only [err,div_eq_mul_inv]
      apply (congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L u) hd).trans
      simp [f, smul_eq_mul, div_eq_mul_inv,hh,ha]
      field_simp [hh,ha] <;> ring
    let U := (d : ℝ)^((m : ℝ)-1)
    let V := T^d / 2
    have hu : 0 ≤ U := by dsimp [U]; positivity
    have hv0 : 0 ≤ V := by dsimp [V]; positivity
    have repIn (t : UnitAddTorus (Fin d)) : AetherFourier.representative t ∈ torusBox d := by
      let z := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t
      change 0 ≤ T • z.val ∧ T • z.val ≤ fun _ => T
      exact ⟨fun j => mul_nonneg hT.le (z.property j).1.le,
        fun j => mul_le_of_le_one_right hT.le (by simpa using (z.property j).2)⟩
    have energyBound (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i)
        (b : ℝ) (hb : 0 ≤ b)
        (h0 : ∀ i x, x ∈ torusBox d → |v x i| ≤ b)
        (hm' : ∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) :
        sobolevNorm s' v ≤
          (ENNReal.ofReal (V * (Fintype.card ι : ℝ) * (2 + U*d) * b^2)) ^ ((1 : ℝ)/2) := by
      let A (k : Fin d → ℤ) (i : ι) := ‖fourierCoeff v k i‖^2
      let W (k : Fin d → ℤ) := 1 + (∑ j, (k j : ℝ)^2)^s'
      have H (f : (Fin d → ℝ) → ℝ) (hb' : ∀ x ∈ torusBox d, |f x| ≤ b) :
          (∫ t : UnitAddTorus (Fin d), ‖(f (AetherFourier.representative t) : ℂ)‖^2) ≤ b^2 := by
        apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          (integrable_const (b^2)) (ae_of_all _ fun t => ?_)) (by simp)
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hb' _ (repIn t)) 2
      have hi (i : ι) : (∑' k, W k * A k i) ≤ (2 + U*d)*b^2 := by
        have S := parsevalContinuous v i (hv i).continuous
        have M (j : Fin d) := directionSum v i j (hv i) (hp i)
        have F := hasSum_sum (s := Finset.univ) (fun j _ => M j)
        have B := (S.mul_left 2).add (F.mul_left U)
        refine (hasSum_le (fun k => ?_) (smoothSummable v i (hv i) (hp i)).hasSum B).trans ?_
        · rw [← Finset.sum_mul]
          calc
            _ ≤ (2 + U * ∑ j, ((k j : ℝ)^2)^m) * ‖fourierCoeff v k i‖^2 :=
              mul_le_mul_of_nonneg_right (weightBound k) (sq_nonneg _)
            _ = _ := by ring
        · have hzero := H _ (h0 i)
          have hfin := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => H _ (hm' i j))
          simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hfin
          nlinarith [mul_le_mul_of_nonneg_left hfin hu]
      have Ss (i : ι) : Summable (fun k => W k * A k i) := smoothSummable v i (hv i) (hp i)
      have SS := hasSum_sum (s := Finset.univ) (fun i _ => (Ss i).hasSum)
      have SV := SS.mul_left V
      unfold sobolevNorm
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      calc
        _ = ∑' k, ENNReal.ofReal (V * ∑ i, W k * A k i) := by
          congr 1; funext k
          rw [← Finset.mul_sum, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hv0 (by dsimp [W]; positivity)),
            ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
          simp only [A, ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]; rfl
        _ = ENNReal.ofReal (V * ∑ i, ∑' k, W k * A k i) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by dsimp [W,A]; positivity) SV.summable,SV.tsum_eq]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hf := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hi i)
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hf
          exact (mul_le_mul_of_nonneg_left hf hv0).trans_eq (by ring)
    let X := Fin d → ℝ
    let Y := (ℝ × C) × X
    have partialSmooth {r : ℕ} (F : Y → ℝ) (hF : ContDiff ℝ (r+1 : ℕ) F) (j : Fin d) :
        ContDiff ℝ r (fun y : Y => D j (fun x => F (y.1,x)) y.2) := by
      let f := fun (y : Y) (x : X) => F (y.1,x)
      have hf : ContDiff ℝ (r+1 : ℕ) (Function.uncurry f) :=
        hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
      exact (hf.fderiv (f := f) contDiff_snd (by simp)).clm_apply contDiff_const
    have jets (j : Fin d) (r : ℕ) (F : Y → ℝ) (hF : ContDiff ℝ r F)
        (hzero : ∀ z x, F ((0,z),x) = 0) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h z x, G ((h,z),x) = (D j)^[r] (fun y => F ((h,z),y)) x := by
      induction r generalizing F with
      | zero => exact ⟨F,hF.continuous,hzero,fun _ _ _ => rfl⟩
      | succ r ih =>
        let F' := fun y : Y => D j (fun x => F (y.1,x)) y.2
        have hz (z x) : F' ((0,z),x) = 0 := by
          dsimp only [F',D]
          simp_rw [hzero]
          simp
        obtain ⟨G,hG,hg0,hg⟩ := ih F' (partialSmooth F hF j) hz
        exact ⟨G,hG,hg0,fun h z x => by rw [hg,Function.iterate_succ_apply]⟩
    have derivFamily (j : Fin d) (i : ι) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h ≠ 0, ∀ z x, G ((h,z),x) = (D j)^[m] (fun y => err h z y i) x := by
      obtain ⟨r,hr⟩ : ∃ r, m = r+1 := by
        cases m with
        | zero => norm_num at hm; linarith
        | succ n => exact ⟨n,rfl⟩
      let F (y : Y) := (1 - deriv σ (a + y.1.1 * poly y.1.2 y.2 i) / deriv σ a) *
        D j (fun x => poly y.1.2 x i) y.2
      have P : ContDiff ℝ (r+1 : ℕ) (fun y : Y => poly y.1.2 y.2 i) :=
        ((polySmooth i).of_le le_top).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
      have S : ContDiff ℝ r (deriv σ) := (contDiff_succ_iff_deriv.mp (by simpa [hr] using hσm : ContDiff ℝ (↑r+1) σ)).2.2
      have hF : ContDiff ℝ r F := by
        apply ContDiff.mul _ (partialSmooth _ P j)
        apply contDiff_const.sub
        apply ContDiff.div_const
        exact S.comp (contDiff_const.add ((contDiff_fst.comp contDiff_fst).mul (P.of_le (by simp))))
      obtain ⟨G,hG,hg0,hg⟩ := jets j r F hF (by simp [F,ha])
      refine ⟨G,hG,hg0,fun h hh z x => ?_⟩
      rw [hg,hr,Function.iterate_succ_apply]
      apply congrArg (fun f => (D j)^[r] f x)
      funext y
      exact (gradError h hh z y (Pi.single j 1) i).symm
    have zeroFamily (i : ι) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h ≠ 0, ∀ z x, G ((h,z),x) = err h z x i := by
      let F (y : Y) := poly y.1.2 y.2 i * (1 - dslope σ a (a + y.1.1 * poly y.1.2 y.2 i) / deriv σ a)
      have hc : Continuous (dslope σ a) := by
        apply continuous_iff_continuousAt.2
        intro x
        rcases eq_or_ne x a with rfl | hn
        · exact continuousAt_dslope_same.2 (hσ.2.2.differentiable (by norm_num) _)
        · exact (continuousAt_dslope_of_ne hn).2 hσ.2.2.continuous.continuousAt
      have P : Continuous (fun y : Y => poly y.1.2 y.2 i) :=
        (polySmooth i).continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      refine ⟨F, P.mul (continuous_const.sub ((hc.comp (continuous_const.add
        ((continuous_fst.comp continuous_fst).mul P))).div_const _)),by simp [F,ha],?_⟩
      intro h hh z x
      have H := sub_smul_dslope σ a (a + h * poly z x i)
      simp only [add_sub_cancel_left, smul_eq_mul] at H
      dsimp [err,F]
      field_simp [hh,ha]
      rw [mul_comm h (poly z x i)] at H
      linarith
    let L := V * (Fintype.card ι : ℝ) * (2 + U*d)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    let b := ε / (Real.sqrt L + 1)
    have hb : 0 < b := by dsimp [b]; positivity
    have hsmall : (ENNReal.ofReal (L*b^2))^((1 : ℝ)/2) ≤ ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow,Real.sqrt_mul hL,Real.sqrt_sq hb.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp [b]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have uniform (G : Y → ℝ) (hG : Continuous G) (hzero : ∀ z x, G ((0,z),x) = 0) :
        ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ c '' K, ∀ x ∈ torusBox d, |G ((h,z),x)| ≤ b := by
      let B := (c '' K) ×ˢ torusBox d
      have hB : IsCompact B := compactCoeffs.prod isCompact_Icc
      letI : CompactSpace B := isCompact_iff_compactSpace.1 hB
      let F := fun (h : ℝ) (y : B) => G ((h,y.val.1),y.val.2)
      have hf : Continuous (Function.uncurry F) := by
        apply hG.comp
        exact (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp
          continuous_snd))).prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      filter_upwards [Metric.tendstoUniformly_iff.mp (Continuous.tendstoUniformly F hf 0) b hb] with h hh
      intro z hz x hx
      have H := hh (⟨(z,x),hz,hx⟩ : B)
      simpa [F,hzero,Real.dist_eq] using H.le
    choose G hG hz hg using zeroFamily
    choose J hJ hj0 hj using derivFamily
    have Ez := Filter.eventually_all.2 (fun i => uniform (G i) (hG i) (hz i))
    have Ej := Filter.eventually_all.2 (fun j => Filter.eventually_all.2
      (fun i => uniform (J j i) (hJ j i) (hj0 j i)))
    have posE : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,h0,hj'⟩ := (Filter.Eventually.and posE
      ((Ez.and Ej).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨A,hA,hev⟩ := realize h
    have heval (v) : A.eval σ v = fun x i =>
        (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a) := funext fun x => funext (hev v x)
    refine ⟨A,hA,fun v _ => heval v ▸ outputMem h v,fun v hv => ?_⟩
    let e : TorusFun d ι := fun x i => err h (c v) x i
    have he (x i) : e x i = fourierProj N v x i -
        (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a) := by simp [e,err,poly_eq]
    have hefun : fourierProj N v - A.eval σ v = e := by
      funext x i; rw [he,Pi.sub_apply,Pi.sub_apply,hev]
    rw [hefun]
    refine (energyBound e (fun i => ?_) (fun i j x => ?_) b hb.le (fun i x hx => ?_)
      (fun i j x hx => ?_)).trans hsmall
    · simpa only [show (fun x => e x i) = _ from funext (fun x => he x i)] using
        (projSmooth v i).sub (outputSmooth h v i)
    · simp only [he,projPeriodic]
    · simpa only [hg i h hh.ne' (c v) x, e] using h0 i (c v) ⟨v,hv,rfl⟩ x hx
    · simpa only [hj j i h hh.ne' (c v) x, e] using hj' j i (c v) ⟨v,hv,rfl⟩ x hx

end FourierNeuralOperator


namespace AetherFourier
open MeasureTheory Set FourierNeuralOperator
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem representative_measurable {d : ℕ} : Measurable (@representative d) := by
  unfold representative
  exact (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).measurable).const_smul (2*Real.pi)

theorem map_representative {d : ℕ} :
    (volume : Measure (UnitAddTorus (Fin d))).map representative =
      ENNReal.ofReal (((2*Real.pi)^d)⁻¹) • torusMeasure d := by
  classical
  have hbox : IsCompact (torusBox d) := isCompact_Icc
  letI : IsFiniteMeasure (torusMeasure d) := ⟨by simpa [torusMeasure] using hbox.measure_lt_top (μ := volume)⟩
  ext s hs
  rw [Measure.map_apply representative_measurable hs,Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  let B := representative ⁻¹' s
  let F : (Fin d → ℝ) → ℂ := s.indicator (fun _ => (1:ℂ))
  have eq : (fun t : UnitAddTorus (Fin d) => F (representative t)) = B.indicator (fun _ => (1:ℂ)) := by
    funext t
    by_cases ht : representative t ∈ s <;> simp [F,B,ht]
  have h := integral_transport F
  rw [eq,integral_indicator_const _ (representative_measurable hs)] at h
  change _ = _ * ∫ x, s.indicator (fun _ => (1:ℂ)) x ∂torusMeasure d at h
  rw [integral_indicator_const _ hs] at h
  have hr := congrArg Complex.re h
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re,← Complex.ofReal_mul] at hr
  simpa [B,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2*Real.pi)^d)⁻¹),Measure.real] using hr

theorem box_parseval {d : ℕ} {ι : Type} (v : TorusFun d ι) (hv : MemL2 v) (i : ι) :
    HasSum (fun k => ‖FourierNeuralOperator.fourierCoeff v k i‖^2)
      ((((2*Real.pi)^d)⁻¹:ℝ) * ∫ x in torusBox d, (v x i)^2) := by
  let g := fun t : UnitAddTorus (Fin d) => (v (representative t) i : ℂ)
  have realMem : MemLp (fun x => v x i) 2 ((volume : Measure (UnitAddTorus (Fin d))).map representative) := by
    rw [map_representative]
    exact (hv i).smul_measure ENNReal.ofReal_ne_top
  have hg : MemLp g 2 volume := by
    exact Complex.ofRealCLM.comp_memLp' (realMem.comp_of_map representative_measurable.aemeasurable)
  let G := hg.toLp g
  have ae : G =ᵐ[volume] g := hg.coeFn_toLp
  have hc k : UnitAddTorus.mFourierCoeff G k = FourierNeuralOperator.fourierCoeff v k i := by
    rw [← coeff_transport]
    apply integral_congr_ae
    exact ae.mono (fun t ht => congrArg (fun z : ℂ => UnitAddTorus.mFourier (-k) t • z) ht)
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff G
  simp_rw [hc] at h
  convert h using 1
  symm
  calc
    _ = ∫ t, ‖g t‖^2 := integral_congr_ae (ae.mono fun t ht => by rw [ht])
    _ = _ := by
      have q := integral_transport (fun x => (((v x i)^2:ℝ):ℂ))
      have hr := congrArg Complex.re q
      rw [integral_complex_ofReal (f := fun t : UnitAddTorus (Fin d) => (v (representative t) i)^2),
        integral_complex_ofReal (μ := torusMeasure d) (f := fun x => (v x i)^2),← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re] at hr
      simpa [g,Real.norm_eq_abs,sq_abs] using hr
end AetherFourier
section
/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

Source: davorrunje/neural-network-proofs, commit f90942517be8b66dd34574212ada69b2130a48e5. Sections combined for pinned-platform use.
-/
section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/

/-! # The Leshno (1993) activation class `M` and polynomial predicates.

This is the first file of the top-down Leshno universal-approximation scaffold. It defines:

* `ClassM σ` — the activation class `M`: `σ` is locally bounded and the closure of its
  discontinuity set is Lebesgue-null;
* `IsAEPolynomial σ` — `σ` agrees Lebesgue-a.e. with a polynomial function (the M-boundary
  notion);
* `IsPolynomialFun σ` — `σ` equals a polynomial function everywhere (the smooth-layer notion);
* `ClassM.of_continuous` — every continuous `σ` is in `M`;
* `isPolynomialFun_of_continuous_of_aePolynomial` — a continuous a.e.-polynomial is an everywhere
  polynomial (bridges the two notions for the smooth engine).
-/

namespace UniversalApproximation.Leshno

open MeasureTheory

/-- The Leshno class `M`: locally bounded, and the closure of the discontinuity set is null. -/
structure ClassM (σ : ℝ → ℝ) : Prop where
  locBdd : ∀ R : ℝ, ∃ C, ∀ t, |t| ≤ R → |σ t| ≤ C
  discNull : volume (closure {t : ℝ | ¬ ContinuousAt σ t}) = 0

/-- `σ` agrees Lebesgue-a.e. with a polynomial function. -/
def IsAEPolynomial (σ : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, σ =ᵐ[volume] fun t => p.eval t

/-- `σ` equals a polynomial function everywhere. -/
def IsPolynomialFun (σ : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, σ = fun t => p.eval t

/-- A continuous function is in class `M` (discontinuity set is empty). -/
theorem ClassM.of_continuous {σ : ℝ → ℝ} (hσ : Continuous σ) : ClassM σ where
  locBdd R := by
    -- On the compact interval `[-R, R]`, continuity gives a bound `C`.
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      (f := σ) hσ.continuousOn
    refine ⟨C, fun t ht => ?_⟩
    have hmem : t ∈ Set.Icc (-R) R := abs_le.mp ht
    have := hC t hmem
    rwa [Real.norm_eq_abs] at this
  discNull := by
    -- A continuous function has no points of discontinuity, so the set is empty.
    have hempty : {t : ℝ | ¬ ContinuousAt σ t} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact hσ.continuousAt
    rw [hempty, closure_empty, measure_empty]

/-- A continuous a.e.-polynomial is an everywhere polynomial. (Bridges the two notions for the
smooth engine.) -/
theorem isPolynomialFun_of_continuous_of_aePolynomial {σ : ℝ → ℝ}
    (hσ : Continuous σ) (h : IsAEPolynomial σ) : IsPolynomialFun σ := by
  obtain ⟨p, hp⟩ := h
  -- Two continuous functions equal `volume`-a.e. on `ℝ` (a measure of full support) are equal
  -- everywhere.
  exact ⟨p, (hσ.ae_eq_iff_eq volume (Polynomial.continuous p)).mp hp⟩

end UniversalApproximation.Leshno
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/

/-! # The generator family, span, and the continuous-core submodule `T`.

This file builds the linear-algebraic / topological scaffold of the Leshno (1993) universal
approximation theorem:

* `genFun σ w b` — a single hidden unit `x ↦ σ (⟪w, x⟫ + b)`, a (possibly discontinuous)
  function `↥K → ℝ`;
* `genSpan σ K` — the linear span of all hidden units, a submodule of the module of *all*
  functions `↥K → ℝ` (generators may be discontinuous, so we cannot stay inside `C(↥K, ℝ)`);
* `ApproxByGen σ K h` — `h` is approximable in sup-norm by elements of `genSpan σ K`;
* `T σ K` — the *continuous core*: the submodule of `C(↥K, ℝ)` of continuous functions that are
  approximable by `genSpan σ K`;
* `genFun_reparam_mem` — the span is invariant under affine reparametrisation of the argument;
* `T_isClosed` — `T σ K` is closed (a sup-norm limit of approximable functions is approximable);
* `DenselyApproximates σ` — the target conclusion: on every compact `K ⊆ ℝⁿ`, every continuous
  function is approximable by `genSpan σ K`;
* `denselyApproximates_of_forall_T_eq_top` — the reduction: if `T σ K = ⊤` for every compact `K`,
  then `σ` densely approximates.
-/

namespace UniversalApproximation.Leshno

open scoped RealInnerProductSpace
open Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single hidden unit: the (possibly discontinuous) function `x ↦ σ (⟪w, x⟫ + b)`. -/
def genFun (σ : ℝ → ℝ) {K : Set E} (w : E) (b : ℝ) : ↥K → ℝ :=
  fun x => σ (⟪w, (x : E)⟫ + b)

/-- The linear span of all hidden units, inside the module of *all* functions `↥K → ℝ`. -/
def genSpan (σ : ℝ → ℝ) (K : Set E) : Submodule ℝ (↥K → ℝ) :=
  Submodule.span ℝ (Set.range fun wb : E × ℝ => genFun σ wb.1 wb.2)

/-- `h` is approximable in sup-norm by elements of `genSpan σ K`. -/
def ApproxByGen (σ : ℝ → ℝ) (K : Set E) (h : ↥K → ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ g ∈ genSpan σ K, ∀ x, |h x - g x| < ε

/-- The zero function is approximable (by `0 ∈ genSpan σ K`). -/
theorem approxByGen_zero (σ : ℝ → ℝ) (K : Set E) : ApproxByGen σ K (0 : ↥K → ℝ) := by
  intro ε hε
  exact ⟨0, Submodule.zero_mem _, fun x => by simp [hε]⟩

/-- Approximability is closed under addition (ε/2-triangle: pick each summand within `ε/2`). -/
theorem ApproxByGen.add {σ : ℝ → ℝ} {K : Set E} {h₁ h₂ : ↥K → ℝ}
    (H₁ : ApproxByGen σ K h₁) (H₂ : ApproxByGen σ K h₂) : ApproxByGen σ K (h₁ + h₂) := by
  intro ε hε
  obtain ⟨g₁, hg₁, hg₁ε⟩ := H₁ (ε / 2) (by linarith)
  obtain ⟨g₂, hg₂, hg₂ε⟩ := H₂ (ε / 2) (by linarith)
  refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, fun x => ?_⟩
  have hrw : (h₁ + h₂) x - (g₁ + g₂) x = (h₁ x - g₁ x) + (h₂ x - g₂ x) := by
    simp only [Pi.add_apply]; ring
  rw [hrw]
  calc |(h₁ x - g₁ x) + (h₂ x - g₂ x)|
      ≤ |h₁ x - g₁ x| + |h₂ x - g₂ x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hg₁ε x) (hg₂ε x)
    _ = ε := by ring

/-- Approximability is closed under scalar multiplication (rescale the tolerance by `|c|`). -/
theorem ApproxByGen.smul {σ : ℝ → ℝ} {K : Set E} (c : ℝ) {h : ↥K → ℝ}
    (H : ApproxByGen σ K h) : ApproxByGen σ K (c • h) := by
  intro ε hε
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    exact ⟨0, Submodule.zero_mem _, fun x => by simp [hε]⟩
  · obtain ⟨g, hg, hgε⟩ := H (ε / |c|) (by positivity)
    refine ⟨c • g, Submodule.smul_mem _ c hg, fun x => ?_⟩
    have heq : |(c • h) x - (c • g) x| = |c| * |h x - g x| := by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_sub, abs_mul]
    rw [heq]
    have hcpos : 0 < |c| := abs_pos.mpr hc
    calc |c| * |h x - g x| < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hgε x) hcpos
      _ = ε := by field_simp

/-- The continuous core: continuous functions approximable by `genSpan σ K`. -/
def T (σ : ℝ → ℝ) (K : Set E) : Submodule ℝ C(↥K, ℝ) where
  carrier := {h | ApproxByGen σ K (h : ↥K → ℝ)}
  add_mem' ha hb := ApproxByGen.add ha hb
  zero_mem' := approxByGen_zero _ _
  smul_mem' c _ ha := ApproxByGen.smul c ha

/-- The span is invariant under affine reparametrisation of the argument. -/
theorem genFun_reparam_mem (σ : ℝ → ℝ) (K : Set E) (lam : ℝ) (w : E) (b c : ℝ) :
    (fun x : ↥K => σ (lam * (⟪w, (x : E)⟫ + b) + c)) ∈ genSpan σ K := by
  have heq : (fun x : ↥K => σ (lam * (⟪w, (x : E)⟫ + b) + c))
      = genFun σ (lam • w) (lam * b + c) := by
    ext x; simp only [genFun]; rw [real_inner_smul_left]; ring_nf
  rw [heq]
  exact Submodule.subset_span ⟨(lam • w, lam * b + c), rfl⟩

/-- `T σ K` is closed (for compact `K`): a sup-norm limit of approximable continuous functions is
approximable.

The carrier of `T` is defined by *uniform* (sup over all of `K`) approximability. For *compact*
`K`, `↥K` is a `CompactSpace`, so `C(↥K, ℝ)` is a metric space whose distance is the sup-norm;
compact-convergence then coincides with uniform convergence and the triangle-inequality argument
goes through. (For non-compact `K` the carrier need not be closed, which is why compactness is
required here.) -/
theorem T_isClosed (σ : ℝ → ℝ) {K : Set E} (hK : IsCompact K) :
    IsClosed (T σ K : Set C(↥K, ℝ)) := by
  haveI := isCompact_iff_compactSpace.mp hK
  apply isClosed_of_closure_subset
  intro h hh
  rw [Metric.mem_closure_iff] at hh
  -- Goal: `h ∈ T σ K`, i.e. `ApproxByGen σ K ⇑h`.
  intro ε hε
  -- Pick `h' ∈ T` within `ε/2` of `h` in sup-norm.
  obtain ⟨h', hh'mem, hh'dist⟩ := hh (ε / 2) (by linarith)
  -- `h'` is approximable: get `g ∈ genSpan` within `ε/2` of `h'` pointwise.
  obtain ⟨g, hg, hgε⟩ := hh'mem (ε / 2) (by linarith)
  refine ⟨g, hg, fun x => ?_⟩
  -- Pointwise: `|h x - h' x| ≤ dist h h' < ε/2`, and `|h' x - g x| < ε/2`; triangle.
  have hpt : |h x - h' x| ≤ dist h h' := by
    have := ContinuousMap.dist_apply_le_dist (f := h) (g := h') x
    rwa [Real.dist_eq] at this
  calc |h x - g x| = |(h x - h' x) + (h' x - g x)| := by ring_nf
    _ ≤ |h x - h' x| + |h' x - g x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hpt hh'dist) (hgε x)
    _ = ε := by ring

/-- The target conclusion: on every compact `K ⊆ ℝⁿ`, every continuous function is approximable
by `genSpan σ K`. -/
def DenselyApproximates (σ : ℝ → ℝ) : Prop :=
  ∀ {n} (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → ∀ (f : C(↥K, ℝ)) {ε},
    0 < ε → ∃ g ∈ genSpan σ K, ∀ x, |f x - g x| < ε

/-- The reduction: if `T σ K = ⊤` for every compact `K`, then `σ` densely approximates. -/
theorem denselyApproximates_of_forall_T_eq_top {σ : ℝ → ℝ}
    (h : ∀ {n} (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → T σ K = ⊤) :
    DenselyApproximates σ := by
  intro n K hK f ε hε
  have hmem : f ∈ T σ K := by rw [h K hK]; exact Submodule.mem_top
  exact hmem ε hε

end UniversalApproximation.Leshno
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/


/-! # A function with a vanishing iterated derivative is a polynomial.
Intended Mathlib home: `Mathlib/Analysis/Calculus/IteratedDeriv/` (confirm with maintainers).

This is the analytic *converse* of the standard Mathlib facts that a polynomial's
iterated derivative eventually vanishes (`Polynomial.iterate_derivative_eq_zero`,
`Polynomial.iterate_derivative_eq_zero_of_degree_lt`). Those go from polynomial to
"derivative is zero"; here we go the other way: vanishing `n`-th derivative forces the
function to *be* a polynomial of degree `< n`. As of the toolchain pin
(`v4.32.0-rc1`) no such statement was found via `lean_leansearch`/`lean_loogle`
(searches returned only the forward direction and the analytic-order characterisation
`natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`). -/


namespace IteratedDerivPolynomial

open Polynomial

-- ---------------------------------------------------------------------------
-- Private helpers for `exists_antideriv`
-- ---------------------------------------------------------------------------

/-- The antiderivative sum has the correct derivative: the `i`-th summand differentiates
to the `i`-th monomial of `q`. -/
private lemma antideriv_sum_derivative (q : Polynomial ℝ) :
    derivative (∑ i ∈ Finset.range (q.natDegree + 1), monomial (i + 1) (q.coeff i / (i + 1)))
      = q := by
  rw [map_sum]
  conv_rhs => rw [q.as_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_monomial, Nat.add_sub_cancel]
  congr 1
  push_cast
  have : ((i : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The antiderivative sum has degree `≤ q.degree + 1`. -/
private lemma antideriv_sum_degree (q : Polynomial ℝ) :
    (∑ i ∈ Finset.range (q.natDegree + 1),
        monomial (i + 1) (q.coeff i / (i + 1))).degree ≤ q.degree + 1 := by
  refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
  rcases eq_or_ne (q.coeff i) 0 with hci | hci
  · simp [hci]
  · refine (degree_monomial_le _ _).trans ?_
    have hile : (i : WithBot ℕ) ≤ q.degree := le_degree_of_ne_zero hci
    calc ((i + 1 : ℕ) : WithBot ℕ) = (i : WithBot ℕ) + 1 := by push_cast; rfl
      _ ≤ q.degree + 1 := by gcongr

/-- Every real polynomial `q` has a polynomial antiderivative `Q` (`Q.derivative = q`) with
`Q.degree ≤ q.degree + 1`. Built coefficientwise as `∑ i, monomial (i+1) (q.coeff i / (i+1))`. -/
theorem exists_antideriv (q : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, derivative Q = q ∧ Q.degree ≤ q.degree + 1 := by
  exact ⟨_, antideriv_sum_derivative q, antideriv_sum_degree q⟩

-- ---------------------------------------------------------------------------
-- Private helpers for `iteratedDeriv_eq_zero_imp_poly`
-- ---------------------------------------------------------------------------

/-- Cast the `ContDiff` hypothesis from `↑(n+1)` to `(↑n : ℕ∞) + 1`. -/
private lemma contDiff_succ_cast {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞) f) : ContDiff ℝ ((n : ℕ∞) + 1) f := by
  exact_mod_cast hf

/-- Extract `Differentiable ℝ f` from `ContDiff ℝ ((↑n) + 1) f`. -/
private lemma differentiable_of_contDiff_succ {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ ((n : ℕ∞) + 1) f) : Differentiable ℝ f :=
  (contDiff_succ_iff_deriv.mp hf).1

/-- Extract `ContDiff ℝ ↑n (deriv f)` from `ContDiff ℝ ((↑n) + 1) f`. -/
private lemma contDiff_deriv_of_succ {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ ((n : ℕ∞) + 1) f) : ContDiff ℝ (n : ℕ∞) (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

/-- The `n`-th iterated derivative of `deriv f` equals the `(n+1)`-th of `f`, so it vanishes. -/
private lemma iteratedDeriv_deriv_eq_zero {f : ℝ → ℝ} {n : ℕ}
    (h : ∀ x, iteratedDeriv (n + 1) f x = 0) :
    ∀ x, iteratedDeriv n (deriv f) x = 0 := fun x => by
  rw [← iteratedDeriv_succ']; exact h x

/-- `HasDerivAt (fun x => Q.eval x) (q.eval x) x` when `Q.derivative = q`. -/
private lemma hasDerivAt_antideriv (Q q : Polynomial ℝ) (hQ : derivative Q = q) (x : ℝ) :
    HasDerivAt (fun x => Q.eval x) (q.eval x) x := by
  have := Q.hasDerivAt x; rwa [hQ] at this

/-- If `deriv f = q.eval` and `HasDerivAt Q.eval (q.eval ·)`, then `deriv (f - Q.eval) = 0`. -/
private lemma deriv_sub_antideriv_eq_zero {f : ℝ → ℝ} {Q q : Polynomial ℝ}
    (hdiff : Differentiable ℝ f)
    (hq : ∀ x, deriv f x = q.eval x)
    (hQderiv : ∀ x, HasDerivAt (fun x => Q.eval x) (q.eval x) x) :
    ∀ x, deriv (fun x => f x - Q.eval x) x = 0 := fun x => by
  have hfx : HasDerivAt f (deriv f x) x := (hdiff x).hasDerivAt
  have : HasDerivAt (fun x => f x - Q.eval x) (deriv f x - q.eval x) x :=
    hfx.sub (hQderiv x)
  rw [this.deriv, hq x, sub_self]

/-- If `deriv (f - Q.eval) = 0` everywhere, then `f - Q.eval` is constant. -/
private lemma sub_antideriv_const {f : ℝ → ℝ} {Q : Polynomial ℝ}
    (hdiff : Differentiable ℝ f)
    (hzero : ∀ x, deriv (fun x => f x - Q.eval x) x = 0) :
    ∀ x y, f x - Q.eval x = f y - Q.eval y :=
  is_const_of_deriv_eq_zero (hdiff.sub Q.differentiable) hzero

/-- If `q.degree < n` (as a `WithBot ℕ` inequality), then `q.degree + 1 ≤ n`. -/
private lemma degree_add_one_le_of_lt {q : Polynomial ℝ} {n : ℕ}
    (hqdeg : q.degree < (n : ℕ)) : (q.degree : WithBot ℕ) + 1 ≤ (n : ℕ) := by
  rcases eq_or_ne q.degree ⊥ with hb | hb
  · simp [hb]
  · obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [← hm] at hqdeg ⊢
    have : m < n := WithBot.coe_lt_coe.mp hqdeg
    calc (m : WithBot ℕ) + 1 = ((m + 1 : ℕ) : WithBot ℕ) := by push_cast; rfl
      _ ≤ (n : ℕ) := by exact_mod_cast Nat.succ_le_of_lt this

/-- `(Q + C c).degree ≤ n` when `Q.degree ≤ q.degree + 1` and `q.degree + 1 ≤ n`. -/
private lemma degree_add_const_le {Q q : Polynomial ℝ} {n : ℕ} (c : ℝ)
    (hQdeg : Q.degree ≤ q.degree + 1)
    (hn : (q.degree : WithBot ℕ) + 1 ≤ (n : ℕ)) :
    (Q + C c).degree ≤ (n : ℕ) :=
  (degree_add_le _ _).trans (max_le (hQdeg.trans hn)
    (degree_C_le.trans (by exact_mod_cast Nat.zero_le _)))

/-- If the `n`-th iterated derivative of `f : ℝ → ℝ` vanishes identically, then `f`
agrees (everywhere) with a polynomial function of degree `< n` (as `Polynomial.degree`, so the
zero polynomial — `degree = ⊥` — is covered at `n = 0`). Needed for the Leshno smooth-engine
step (a nonpolynomial smooth function has some nonvanishing derivative of every order).
Leshno et al. 1993 / Pinkus, Acta Numerica 1999, Thm 3.1.

Proof: induction on `n` via `iteratedDeriv_succ'` (the `n`-th derivative is the `(n-1)`-th
derivative of `deriv f`). Base case `n = 0` gives `f = 0`, take `p = 0`. In the step, the IH
yields a polynomial `q` with `deriv f = q.eval` and `q.degree < n`; we integrate `q` to a
polynomial antiderivative `Q` (built coefficientwise, with `Q.derivative = q`), so
`deriv (f - Q.eval) = 0`, hence `f - Q.eval` is constant (`is_const_of_deriv_eq_zero`) and
`f = (Q + C c).eval` with `(Q + C c).degree < n + 1`. -/
theorem iteratedDeriv_eq_zero_imp_poly {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n : ℕ∞) f) (h : ∀ x, iteratedDeriv n f x = 0) :
    ∃ p : Polynomial ℝ, (∀ x, f x = p.eval x) ∧ p.degree < (n : ℕ) := by
  induction n generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero] at h
    exact ⟨0, fun x => by simp [h x], by simp [degree_zero]⟩
  | succ n ih =>
    have hsucc : ContDiff ℝ ((n : ℕ∞) + 1) f := contDiff_succ_cast hf
    have hdiff : Differentiable ℝ f := differentiable_of_contDiff_succ hsucc
    have hderiv : ContDiff ℝ (n : ℕ∞) (deriv f) := contDiff_deriv_of_succ hsucc
    obtain ⟨q, hq, hqdeg⟩ := ih hderiv (iteratedDeriv_deriv_eq_zero h)
    obtain ⟨Q, hQ, hQdeg⟩ := exists_antideriv q
    have hQderiv : ∀ x, HasDerivAt (fun x => Q.eval x) (q.eval x) x :=
      hasDerivAt_antideriv Q q hQ
    have hconst : ∀ x y, f x - Q.eval x = f y - Q.eval y :=
      sub_antideriv_const hdiff (deriv_sub_antideriv_eq_zero hdiff hq hQderiv)
    set c := f 0 - Q.eval 0 with hc
    have hn : (q.degree : WithBot ℕ) + 1 ≤ (n : ℕ) := degree_add_one_le_of_lt hqdeg
    refine ⟨Q + C c, fun x => ?_, lt_of_le_of_lt (degree_add_const_le c hQdeg hn) ?_⟩
    · have heq := hconst x 0
      rw [← hc] at heq
      have : f x = Q.eval x + c := by linarith
      rw [this]; simp
    · exact_mod_cast Nat.lt_succ_self n

/-- The `n`-th iterate of `deriv` applied to a polynomial's evaluation map is the evaluation map of
the `n`-th iterate of `Polynomial.derivative`:
`deriv^[n] (fun x => q.eval x) = fun x => (derivative^[n] q).eval x`. -/
theorem iteratedDeriv_eval (n : ℕ) (q : Polynomial ℝ) :
    deriv^[n] (fun x => q.eval x) = fun x => (derivative^[n] q).eval x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih]
    funext x
    rw [Polynomial.deriv, Function.iterate_succ', Function.comp_apply]

/-- The converse direction: a polynomial of `natDegree ≤ d` has vanishing `(d+1)`-st iterated
derivative (as a function `ℝ → ℝ`). -/
theorem iteratedDeriv_succ_eq_zero_of_natDegree_le {p : Polynomial ℝ} {d : ℕ}
    (hp : p.natDegree ≤ d) :
    iteratedDeriv (d + 1) (fun x => p.eval x) = 0 := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eval (d + 1) p,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hp)]
  funext x
  rw [Polynomial.eval_zero]
  rfl

end IteratedDerivPolynomial
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/

/-! # The univariate smooth derivative-trick engine for the Leshno UAT.

This file works abstractly on `C(↥I, ℝ)` for a compact real set `I`, with the (closed) span of
all dilated/translated copies of a fixed `g : ℝ → ℝ`. The univariate target of the Leshno (1993)
universal-approximation theorem, in its smooth-activation reduction, is the statement that the
closure of this span is everything (`⊤`) whenever `g` is smooth and not (everywhere) a polynomial.

* `Sg g I hg` — the `ℝ`-submodule of `C(↥I, ℝ)` spanned by `t ↦ g (λ t + b)` over all `(λ, b)`;
* `deriv_pow_mem` (B1, **leaf**) — `t ↦ tᵏ · g⁽ᵏ⁾(λ t + b)` lies in the closure of `Sg g`;
* `exists_deriv_ne` (B2) — a smooth non-polynomial has a nonzero `k`-th derivative for each `k`;
* `smooth_engine` (B3, glue) — the closed span is all of `C(↥I, ℝ)`.
-/

namespace UniversalApproximation.Leshno

open Topology IteratedDerivPolynomial
open scoped ContDiff

/-- The span of dilated/translated copies of `g`, inside `C(I,ℝ)` for a compact real set `I`. -/
def Sg (g : ℝ → ℝ) (I : Set ℝ) (hg : Continuous g) : Submodule ℝ C(↥I, ℝ) :=
  Submodule.span ℝ (Set.range fun lb : ℝ × ℝ =>
    (⟨fun t => g (lb.1 * (t : ℝ) + lb.2), by fun_prop⟩ : C(↥I, ℝ)))

/-- Per-point Taylor/MVT bound: if `‖G' − G' u‖ ≤ ε` along the whole segment from `u` to
`u + h`, then `‖G (u+h) − G u − h · G' u‖ ≤ ε · |h|`.  Here `G' = deriv G`. -/
private lemma taylor_seg_bound {G : ℝ → ℝ} (hG : Differentiable ℝ G) (u h ε : ℝ)
    (hseg : ∀ x ∈ segment ℝ u (u + h), |deriv G x - deriv G u| ≤ ε) :
    |G (u + h) - G u - h * deriv G u| ≤ ε * |h| := by
  -- Apply the convex mean-value bound to `f x = G x - x * deriv G u`,
  -- whose derivative is `deriv G x - deriv G u`.
  set f : ℝ → ℝ := fun x => G x - x * deriv G u with hf
  set f' : ℝ → ℝ := fun x => deriv G x - deriv G u with hf'
  have hderiv : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt G (deriv G x) x := (hG x).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => y * deriv G u) (deriv G u) x := by
      simpa using (hasDerivAt_id x).mul_const (deriv G u)
    exact h1.sub h2
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := segment ℝ u (u + h)) (C := ε)
    (fun x _ => (hderiv x).hasDerivWithinAt)
    (fun x hx => by simpa [Real.norm_eq_abs] using hseg x hx)
    (convex_segment u (u + h)) (left_mem_segment ℝ u (u + h)) (right_mem_segment ℝ u (u + h))
  -- `f (u+h) - f u = G(u+h) - G u - h * deriv G u`.
  have hfe : f (u + h) - f u = G (u + h) - G u - h * deriv G u := by
    simp only [hf]; ring
  rw [hfe] at hbound
  calc |G (u + h) - G u - h * deriv G u| = ‖G (u + h) - G u - h * deriv G u‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ ε * ‖(u + h) - u‖ := hbound
    _ = ε * |h| := by rw [Real.norm_eq_abs]; ring_nf

/-- Difference-quotient form of the Taylor bound. For differentiable `G`, `s ≠ 0`, and a segment
bound `|G' − G' u| ≤ ε` along `[u, u + s·w]`, the quotient `(G (u + s·w) − G u)/s` differs from the
linear guess `w · G' u` by at most `ε · |w|`.  (Special case `h = s·w` of `taylor_seg_bound`,
divided by `s`.) -/
private lemma diff_quot_bound {G : ℝ → ℝ} (hG : Differentiable ℝ G) (u w s ε : ℝ) (hs : s ≠ 0)
    (hseg : ∀ x ∈ segment ℝ u (u + s * w), |deriv G x - deriv G u| ≤ ε) :
    |(G (u + s * w) - G u) / s - w * deriv G u| ≤ ε * |w| := by
  have htaylor := taylor_seg_bound hG u (s * w) ε hseg
  have heq : (G (u + s * w) - G u) / s - w * deriv G u
      = (G (u + s * w) - G u - (s * w) * deriv G u) / s := by
    field_simp
  rw [heq, abs_div, div_le_iff₀ (by positivity)]
  calc |G (u + s * w) - G u - s * w * deriv G u|
      ≤ ε * |s * w| := htaylor
    _ = ε * (|s| * |w|) := by rw [abs_mul]
    _ = ε * |w| * |s| := by ring

/-- Region containment for the segment used in `deriv_pow_mem`. With `R = |lam|·M + |b| + M`,
`|tv| ≤ M`, and `|s| ≤ 1`, the whole segment from `u = lam·tv + b` to `u + s·tv` lies in the
compact interval `Icc (-R) R`; a per-point `|x − u| ≤ |s·tv|` bound is returned alongside. -/
private lemma seg_in_region (lam b M tv s : ℝ) (hM : |tv| ≤ M) (hs : |s| ≤ 1) :
    ∀ x ∈ segment ℝ (lam * tv + b) (lam * tv + b + s * tv),
      x ∈ Set.Icc (-(|lam| * M + |b| + M)) (|lam| * M + |b| + M)
        ∧ |x - (lam * tv + b)| ≤ |s * tv| := by
  have hMnn : 0 ≤ M := le_trans (abs_nonneg tv) hM
  set R : ℝ := |lam| * M + |b| + M with hR
  set u : ℝ := lam * tv + b with hu
  have huabs : |u| ≤ |lam| * M + |b| := by
    calc |u| = |lam * tv + b| := by rw [hu]
      _ ≤ |lam * tv| + |b| := abs_add_le _ _
      _ = |lam| * |tv| + |b| := by rw [abs_mul]
      _ ≤ |lam| * M + |b| := by gcongr
  have hu_mem : u ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc, hR]; rw [abs_le] at huabs
    constructor <;> [linarith [huabs.1, hMnn]; linarith [huabs.2, hMnn]]
  have huhabs : |u + s * tv| ≤ R := by
    calc |u + s * tv| ≤ |u| + |s * tv| := abs_add_le _ _
      _ = |u| + |s| * |tv| := by rw [abs_mul]
      _ ≤ (|lam| * M + |b|) + 1 * M := by gcongr
      _ = R := by rw [hR]; ring
  have huh : u + s * tv ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc]; rw [abs_le] at huhabs
    exact ⟨by linarith [huhabs.1], huhabs.2⟩
  intro x hx
  refine ⟨(convex_Icc (-R) R).segment_subset hu_mem huh hx, ?_⟩
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := hx
  have hxsub : a • u + c • (u + s * tv) - u = c * (s * tv) := by
    simp only [smul_eq_mul]; linear_combination u * hac
  rw [hxsub, abs_mul]
  calc |c| * |s * tv| ≤ 1 * |s * tv| := by
        gcongr; rw [abs_of_nonneg hc]; linarith [hac]
    _ = |s * tv| := one_mul _

/-- B1 (leaf). For smooth `g`, the function `t ↦ tᵏ · g⁽ᵏ⁾(λt+b)` lies in the closure of `Sg g`.

Proved by induction on `k` (generalizing `λ, b`). The base case is a generator of `Sg g`. For the
step, with `G := g⁽ᵏ⁾`, the difference quotients `D_s := s⁻¹ · (Φ_{λ+s} − Φ_λ)`, where
`Φ_μ(t) = tᵏ · G(μ t + b)` is the `k`-case map (in `closure (Sg g)` by the IH at dilation `μ`), lie
in `closure (Sg g)` since it is a submodule. As `s → 0` they converge **uniformly on the compact
`I`** to `Ψ(t) = tᵏ⁺¹ · g⁽ᵏ⁺¹⁾(λt+b)`: a per-point Taylor/MVT bound (`taylor_seg_bound`, via
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) plus uniform continuity of `G'` on a compact
interval containing every `λt+b` give a uniform error estimate. As `closure (Sg g)` is closed
(`Submodule.isClosed_topologicalClosure`), the limit `Ψ` lies in it (`IsClosed.mem_of_tendsto`
along `sₙ = 1/(n+1)`). -/
theorem deriv_pow_mem {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (I : Set ℝ) (hI : IsCompact I)
    (k : ℕ) (lam b : ℝ) :
    (⟨fun t => (t : ℝ) ^ k * iteratedDeriv k g (lam * (t : ℝ) + b), by
        have := hg.continuous_iteratedDeriv k (by exact_mod_cast le_top); fun_prop⟩ : C(↥I, ℝ))
      ∈ (Sg g I hg.continuous).topologicalClosure := by
  haveI : CompactSpace (↥I) := isCompact_iff_compactSpace.mp hI
  induction k generalizing lam b with
  | zero =>
      have hmem : (⟨fun t => g (lam * (t : ℝ) + b), by fun_prop⟩ : C(↥I, ℝ))
          ∈ Sg g I hg.continuous :=
        Submodule.subset_span ⟨(lam, b), rfl⟩
      have heq : (⟨fun t => (t : ℝ) ^ 0 * iteratedDeriv 0 g (lam * (t : ℝ) + b), by
            have := hg.continuous_iteratedDeriv 0 (by exact_mod_cast le_top); fun_prop⟩ : C(↥I, ℝ))
          = (⟨fun t => g (lam * (t : ℝ) + b), by fun_prop⟩ : C(↥I, ℝ)) := by
        ext t; simp
      rw [heq]
      exact Submodule.le_topologicalClosure _ hmem
  | succ k ih =>
      -- Notation. `G = g⁽ᵏ⁾`; its derivative is `g⁽ᵏ⁺¹⁾`.
      set G : ℝ → ℝ := iteratedDeriv k g with hGdef
      have hGdiff : Differentiable ℝ G :=
        hg.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top k)
      have hG'cont : Continuous (deriv G) := by
        have : deriv G = iteratedDeriv (k + 1) g := (iteratedDeriv_succ).symm
        rw [this]
        exact hg.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top)
      -- The target continuous map `Ψ`.
      set Ψ : C(↥I, ℝ) := ⟨fun t => (t : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) g (lam * (t : ℝ) + b),
        by have := hg.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top); fun_prop⟩ with hΨ
      -- A uniform bound `M ≥ 1` on `|t|` for `t ∈ I`.
      obtain ⟨M, hM1, hMbd⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ↥I, |(t : ℝ)| ≤ M := by
        obtain ⟨C, hC⟩ := (isCompact_range (f := fun t : ↥I => |(t : ℝ)|)
          (by fun_prop)).bddAbove
        refine ⟨max 1 C, le_max_left _ _, fun t => le_trans ?_ (le_max_right _ _)⟩
        exact hC ⟨t, rfl⟩
      -- A compact interval containing every segment endpoint `lam*t+b` and `(lam+s)*t+b`, |s|≤1.
      set R : ℝ := |lam| * M + |b| + M with hR
      have hRcont : ContinuousOn (deriv G) (Set.Icc (-R) R) := hG'cont.continuousOn
      have hUC : UniformContinuousOn (deriv G) (Set.Icc (-R) R) :=
        (isCompact_Icc).uniformContinuousOn_of_continuous hRcont
      -- The dilation/shift function from the inductive hypothesis, as a continuous map.
      set Φ : ℝ → C(↥I, ℝ) := fun s => ⟨fun t => (t : ℝ) ^ k * G (s * (t : ℝ) + b), by
        have := hg.continuous_iteratedDeriv k (by exact_mod_cast le_top); fun_prop⟩ with hΦ
      have hΦmem : ∀ s : ℝ, Φ s ∈ (Sg g I hg.continuous).topologicalClosure := fun s => ih s b
      -- Difference-quotient continuous map `D s` for `s ≠ 0`.
      set D : ℝ → C(↥I, ℝ) := fun s => s⁻¹ • (Φ (lam + s) - Φ lam) with hD
      have hDmem : ∀ s : ℝ, D s ∈ (Sg g I hg.continuous).topologicalClosure := by
        intro s
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hΦmem (lam + s)) (hΦmem lam))
      -- Pointwise value of `D s`.
      have hDval : ∀ (s : ℝ) (t : ↥I), D s t
          = (t : ℝ) ^ k * ((G ((lam + s) * (t : ℝ) + b) - G (lam * (t : ℝ) + b)) / s) := by
        intro s t
        simp only [hD, ContinuousMap.smul_apply, ContinuousMap.sub_apply, hΦ,
          ContinuousMap.coe_mk, smul_eq_mul]
        ring
      -- Pointwise value of `Ψ`, rewriting `g⁽ᵏ⁺¹⁾ = (g⁽ᵏ⁾)' = G'`.
      have hΨval : ∀ t : ↥I, Ψ t = (t : ℝ) ^ k * ((t : ℝ) * deriv G (lam * (t : ℝ) + b)) := by
        intro t
        simp only [hΨ, ContinuousMap.coe_mk, hGdef]
        rw [show iteratedDeriv (k + 1) g = deriv (iteratedDeriv k g) from iteratedDeriv_succ]
        ring
      -- The core uniform bound: `dist (D s) Ψ ≤ ε` for small enough `|s|`.
      have key : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ s : ℝ, 0 < |s| → |s| ≤ δ →
          dist (D s) Ψ ≤ ε := by
        intro ε hε
        -- Uniform continuity gives `δ₀` for the error tolerance `ε / M^(k+1)`.
        have hMk : (0:ℝ) < M ^ (k + 1) := by positivity
        set ε' : ℝ := ε / M ^ (k + 1) with hε'
        have hε'pos : 0 < ε' := by positivity
        obtain ⟨δ₀, hδ₀pos, hδ₀⟩ :=
          (Metric.uniformContinuousOn_iff_le.mp hUC) ε' hε'pos
        -- Choose `δ = min (δ₀ / M) 1`, so that `|s| ≤ δ` controls both segment diameter and region.
        refine ⟨min (δ₀ / M) 1, by positivity, ?_⟩
        intro s hs0 hsδ
        have hsM : |s| ≤ 1 := le_trans hsδ (min_le_right _ _)
        have hsδ₀ : |s| * M ≤ δ₀ := by
          have : |s| ≤ δ₀ / M := le_trans hsδ (min_le_left _ _)
          calc |s| * M ≤ (δ₀ / M) * M := by gcongr
            _ = δ₀ := by field_simp
        rw [ContinuousMap.dist_le hε.le]
        intro t
        -- pointwise: write `u = lam*t+b`, `h = s*t`.
        set tv : ℝ := (t : ℝ) with htv
        set u : ℝ := lam * tv + b with hu
        have htvM : |tv| ≤ M := hMbd t
        have hs0' : s ≠ 0 := by
          intro h; rw [h, abs_zero] at hs0; exact lt_irrefl 0 hs0
        -- The whole segment lies in the region `Icc (-R) R`, with `|x − u| ≤ |s·tv|`.
        have hregion := seg_in_region lam b M tv s htvM hsM
        -- Segment `G'`-oscillation is `≤ ε'` by uniform continuity on the region.
        have hsegbound : ∀ x ∈ segment ℝ u (u + s * tv), |deriv G x - deriv G u| ≤ ε' := by
          intro x hx
          obtain ⟨hxIcc, hxu⟩ := hregion x hx
          have hu_mem : u ∈ Set.Icc (-R) R := by
            simpa [hR, hu] using
              (hregion u (left_mem_segment ℝ u (u + s * tv))).1
          have hdist : dist x u ≤ δ₀ := by
            calc dist x u = |x - u| := Real.dist_eq x u
              _ ≤ |s * tv| := hxu
              _ = |s| * |tv| := by rw [abs_mul]
              _ ≤ |s| * M := by gcongr
              _ ≤ δ₀ := hsδ₀
          have hduc := hδ₀ x (by simpa [hR, hu] using hxIcc) u hu_mem hdist
          rwa [Real.dist_eq] at hduc
        -- Difference-quotient bound `|(G(u+s·tv)−G u)/s − tv·G' u| ≤ ε'·|tv|`.
        have hquot : |(G (u + s * tv) - G u) / s - tv * deriv G u| ≤ ε' * |tv| :=
          diff_quot_bound hGdiff u tv s ε' hs0' hsegbound
        -- Multiply through by `t^k` and bound by `ε`.
        rw [Real.dist_eq, hDval s t, hΨval t]
        -- restate using `tv`, `u`.
        rw [show ((lam + s) * (t : ℝ) + b) = u + s * tv by rw [hu, htv]; ring,
            show (lam * (t : ℝ) + b) = u by rw [hu, htv]]
        have hstep : |(t : ℝ) ^ k * ((G (u + s * tv) - G u) / s)
            - (t : ℝ) ^ k * (tv * deriv G u)|
            ≤ |tv| ^ k * (ε' * |tv|) := by
          rw [← mul_sub, abs_mul]
          have : |(t : ℝ) ^ k| = |tv| ^ k := by rw [htv, abs_pow]
          rw [this]
          gcongr
        calc |(t : ℝ) ^ k * ((G (u + s * tv) - G u) / s) - (t : ℝ) ^ k * (tv * deriv G u)|
            ≤ |tv| ^ k * (ε' * |tv|) := hstep
          _ = ε' * (|tv| ^ k * |tv|) := by ring
          _ = ε' * |tv| ^ (k + 1) := by rw [pow_succ]
          _ ≤ ε' * M ^ (k + 1) := by gcongr
          _ = ε := by rw [hε']; field_simp
      -- Conclude: `Ψ` is a limit of `D (1/(n+1)) ∈ closure`, and the closure is closed.
      have hclosed : IsClosed ((Sg g I hg.continuous).topologicalClosure : Set C(↥I, ℝ)) :=
        (Sg g I hg.continuous).isClosed_topologicalClosure
      have htend : Filter.Tendsto (fun n : ℕ => D (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 Ψ) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ, hδpos, hδ⟩ := key (ε / 2) (by positivity)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        refine ⟨N, fun n hn => ?_⟩
        have hspos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have hsle : (1 : ℝ) / ((n : ℝ) + 1) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ hδpos] at hN
          have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [hN, hNn]
        have hb := hδ (1 / ((n : ℝ) + 1)) (by rwa [abs_of_pos hspos]) (by rwa [abs_of_pos hspos])
        have hb2 : dist (D (1 / ((n : ℝ) + 1))) Ψ ≤ ε / 2 := hb
        linarith
      have hev : ∀ᶠ n : ℕ in Filter.atTop, (fun n : ℕ => D (1 / ((n : ℝ) + 1))) n
          ∈ ((Sg g I hg.continuous).topologicalClosure : Set C(↥I, ℝ)) :=
        Filter.Eventually.of_forall (fun n => hDmem _)
      exact hclosed.mem_of_tendsto htend hev

/-- B2. A smooth non(everywhere-)polynomial has, for every order `k`, a point where the
`k`-th derivative is nonzero. This is the contrapositive of
`iteratedDeriv_eq_zero_imp_poly`: if `g⁽ᵏ⁾` vanished everywhere, `g` would be a polynomial. -/
theorem exists_deriv_ne {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hnp : ¬ IsPolynomialFun g) (k : ℕ) : ∃ b, iteratedDeriv k g b ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, _⟩ :=
    iteratedDeriv_eq_zero_imp_poly (f := g) (n := k) (hg.of_le (by exact_mod_cast le_top)) h
  exact hnp ⟨p, funext hp⟩

/-- Every monomial `t ↦ tᵏ` lies in the closed span `Sg g`. Combines `deriv_pow_mem` at dilation
`λ = 0` (giving `(g⁽ᵏ⁾ b) • (t ↦ tᵏ)`) with a nonzero `g⁽ᵏ⁾ b` from `exists_deriv_ne`, then divides
out the scalar using that the closure is a submodule. -/
private lemma monomial_mem {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hnp : ¬ IsPolynomialFun g)
    (I : Set ℝ) (hI : IsCompact I) (k : ℕ) :
    (⟨fun t => (t : ℝ) ^ k, by fun_prop⟩ : C(↥I, ℝ))
      ∈ (Sg g I hg.continuous).topologicalClosure := by
  obtain ⟨b, hb⟩ := exists_deriv_ne hg hnp k
  have hmem := deriv_pow_mem hg I hI k 0 b
  -- the generator `t ↦ tᵏ · g⁽ᵏ⁾(0·t+b) = (g⁽ᵏ⁾ b) • (t ↦ tᵏ)`.
  have hsmul : (⟨fun t => (t : ℝ) ^ k * iteratedDeriv k g (0 * (t : ℝ) + b), by
        have := hg.continuous_iteratedDeriv k (by exact_mod_cast le_top); fun_prop⟩ : C(↥I, ℝ))
      = iteratedDeriv k g b • (⟨fun t => (t : ℝ) ^ k, by fun_prop⟩ : C(↥I, ℝ)) := by
    ext t
    simp [mul_comm]
  rw [hsmul] at hmem
  have := (Sg g I hg.continuous).topologicalClosure.smul_mem (iteratedDeriv k g b)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at this

/-- B3 (glue). For smooth non-polynomial `g`, the closed span of its dilations/translations is all
of `C(I,ℝ)` on every compact set `I`. -/
theorem smooth_engine {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hnp : ¬ IsPolynomialFun g)
    (I : Set ℝ) (hI : IsCompact I) :
    (Sg g I hg.continuous).topologicalClosure = ⊤ := by
  haveI : CompactSpace (↥I) := isCompact_iff_compactSpace.mp hI
  set C := (Sg g I hg.continuous).topologicalClosure with hC
  -- Step 1+2: every monomial `t ↦ tᵏ` lies in the closure `C`.
  have hmono : ∀ k : ℕ, (⟨fun t => (t : ℝ) ^ k, by fun_prop⟩ : C(↥I, ℝ)) ∈ C :=
    fun k => monomial_mem hg hnp I hI k
  -- Step 3: every polynomial function lies in `C` (by polynomial induction, `C` a submodule).
  have hpoly : ∀ p : Polynomial ℝ, p.toContinuousMapOn I ∈ C := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        have : (p + q).toContinuousMapOn I = p.toContinuousMapOn I + q.toContinuousMapOn I := by
          ext t; simp
        rw [this]; exact C.add_mem hp hq
    | monomial n a =>
        have : (Polynomial.monomial n a).toContinuousMapOn I
            = a • (⟨fun t => (t : ℝ) ^ n, by fun_prop⟩ : C(↥I, ℝ)) := by
          ext t; simp
        rw [this]; exact C.smul_mem a (hmono n)
  -- Step 4: polynomial functions are dense (Stone–Weierstrass); `C` is closed and contains them.
  -- It suffices that `C` (as a set) is all of `C(↥I,ℝ)`.
  rw [eq_top_iff]
  intro f _
  -- Polynomial functions are a dense subset, and `C` is a closed superset, so `C` contains `f`.
  have hSW : closure (polynomialFunctions I : Set C(↥I, ℝ)) = Set.univ := by
    have := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (polynomialFunctions I) (polynomialFunctions_separatesPoints I)
    have h2 := congrArg (fun s : Subalgebra ℝ C(↥I, ℝ) => (s : Set C(↥I, ℝ))) this
    rwa [Subalgebra.topologicalClosure_coe, Algebra.coe_top] at h2
  have hsub : (polynomialFunctions I : Set C(↥I, ℝ)) ⊆ (C : Set C(↥I, ℝ)) := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    exact hpoly p
  have hclosed : closure (polynomialFunctions I : Set C(↥I, ℝ)) ⊆ (C : Set C(↥I, ℝ)) :=
    closure_minimal hsub (Sg g I hg.continuous).isClosed_topologicalClosure
  have : f ∈ (C : Set C(↥I, ℝ)) := hclosed (by rw [hSW]; trivial)
  exact this

end UniversalApproximation.Leshno
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/

/-! # Mollification: definition and the convolution identity.

Split out of `Mollify.lean` so the consumer `Mollify.exists_nonpoly_mollify` can refer to `mollify`
and bridge to the decoupled `ConvolutionDegreeBound.exists_uniform_degree_bound` (stated over plain
`convolution`) without a circular import. -/

namespace UniversalApproximation.Leshno

open MeasureTheory

open scoped ContDiff

/-- Mollification of `σ` by a smooth compactly-supported kernel `φ` (convolution). -/
noncomputable def mollify (σ φ : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ y, σ (x - y) * φ y

/-- `mollify σ φ` is the Mathlib (scalar-multiplication) convolution `φ ⋆ σ`: indeed
`(φ ⋆ σ) x = ∫ t, φ t * σ (x - t)`, whose integrand agrees with `σ (x - t) * φ t` by `mul_comm`. -/
theorem mollify_eq_convolution (σ φ : ℝ → ℝ) :
    mollify σ φ = convolution φ σ (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  rw [convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp [mul_comm]

end UniversalApproximation.Leshno
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/


/-! # Uniform Riemann-sum approximation of a convolution against a continuous kernel.
Intended Mathlib home: `Mathlib/Analysis/Convolution` (confirm with maintainers). -/

namespace UniformRiemannConvolution

open MeasureTheory Topology

/-- Point-sampling Riemann sum of `y ↦ f (s - y) * φ y` over `m` equal cells of `Icc (-M) M`. -/
noncomputable def riemannSum (f φ : ℝ → ℝ) (M : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m,
    f (s - (-M + (i : ℝ) * (2 * M / m))) * φ (-M + (i : ℝ) * (2 * M / m)) * (2 * M / m)

/-! ### Shared equispaced cell skeleton

The `f`-agnostic geometry shared by both Riemann proofs: the node sequence `node M Δ i = -M + i·Δ`
with its basic facts, the mesh-below-threshold argument, and the integral↔cell-sum rewrites. -/

/-- Left endpoint of the `i`-th equispaced cell of width `Δ` starting at `-M`. -/
private def node (M Δ : ℝ) (i : ℕ) : ℝ := -M + (i : ℝ) * Δ

private theorem node_zero (M Δ : ℝ) : node M Δ 0 = -M := by simp [node]

private theorem node_step (M Δ : ℝ) (i : ℕ) : node M Δ (i + 1) - node M Δ i = Δ := by
  simp only [node]; push_cast; ring

private theorem node_last {M Δ : ℝ} {m : ℕ} (hΔ : Δ = 2 * M / m) (hmpos : (0 : ℝ) < m) :
    node M Δ m = M := by
  simp only [node, hΔ]; field_simp; ring

private theorem node_le {Δ : ℝ} (M : ℝ) (hΔpos : 0 < Δ) (i : ℕ) :
    node M Δ i ≤ node M Δ (i + 1) := by
  have := node_step M Δ i; linarith

private theorem node_mono {Δ : ℝ} (M : ℝ) (hΔpos : 0 < Δ) {i j : ℕ} (hij : i ≤ j) :
    node M Δ i ≤ node M Δ j := by
  simp only [node]
  have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  nlinarith [hΔpos]

private theorem node_lb {Δ : ℝ} (M : ℝ) (hΔpos : 0 < Δ) (i : ℕ) : -M ≤ node M Δ i := by
  simp only [node]; have : (0 : ℝ) ≤ (i : ℝ) * Δ := by positivity
  linarith

private theorem node_ub {M Δ : ℝ} {m : ℕ} (hΔ : Δ = 2 * M / m) (hmpos : (0 : ℝ) < m)
    (hΔpos : 0 < Δ) {i : ℕ} (hi : i ≤ m) : node M Δ i ≤ M := by
  have hmono : node M Δ i ≤ node M Δ m := node_mono M hΔpos hi
  rwa [node_last hΔ hmpos] at hmono

/-- From `m ≥ ⌈2M/R⌉ + 1` and `0 < R`, the cell width `2M/m` is below the threshold `R`. -/
private theorem mesh_lt {M R : ℝ} (hRpos : 0 < R) {m : ℕ}
    (hm : Nat.ceil (2 * M / R) + 1 ≤ m) (hmpos : (0 : ℝ) < m) : 2 * M / m < R := by
  rw [div_lt_iff₀ hmpos]
  have h1 : 2 * M / R < m := by
    calc 2 * M / R ≤ Nat.ceil (2 * M / R) := Nat.le_ceil _
      _ < (Nat.ceil (2 * M / R) + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
      _ ≤ m := by exact_mod_cast hm
  rw [div_lt_iff₀ hRpos] at h1
  linarith

/-- The convolution integral, for `φ` supported in `Icc (-M) M`, as a sum over the `m` cells. -/
private theorem riemann_integral_eq_cell_sum {f φ : ℝ → ℝ} {M Δ : ℝ} {m : ℕ}
    (hMM : (-M : ℝ) ≤ M) (hΔ : Δ = 2 * M / m) (hmpos : (0 : ℝ) < m)
    (hsupp : Function.support φ ⊆ Set.Icc (-M) M) (s : ℝ)
    (hII : ∀ i, IntervalIntegrable (fun y => f (s - y) * φ y) MeasureTheory.volume
      (node M Δ i) (node M Δ (i + 1))) :
    (∫ y, f (s - y) * φ y)
      = ∑ i ∈ Finset.range m, ∫ y in (node M Δ i)..(node M Δ (i + 1)), f (s - y) * φ y := by
  have g_eq : (∫ y, f (s - y) * φ y) = ∫ y in (-M)..M, f (s - y) * φ y := by
    rw [intervalIntegral.integral_of_le hMM]
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Icc (-M) M) (f := fun y => f (s - y) * φ y)]
    intro y hy
    have : φ y = 0 := by by_contra h; exact hy (hsupp h)
    rw [this, mul_zero]
  have hsum :
      ∑ i ∈ Finset.range m, ∫ y in (node M Δ i)..(node M Δ (i + 1)), f (s - y) * φ y
        = ∫ y in (node M Δ 0)..(node M Δ m), f (s - y) * φ y :=
    intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hII k)
  rw [node_zero M Δ, node_last hΔ hmpos] at hsum
  rw [g_eq, ← hsum]

/-- The point-sampling Riemann sum as a sum of constant-integrand cell integrals. -/
private theorem riemannSum_eq_cell_sum (f φ : ℝ → ℝ) {M Δ : ℝ} {m : ℕ}
    (hΔ : Δ = 2 * M / m) (s : ℝ) :
    riemannSum f φ M m s
      = ∑ i ∈ Finset.range m,
        ∫ _y in (node M Δ i)..(node M Δ (i + 1)), f (s - node M Δ i) * φ (node M Δ i) := by
  rw [riemannSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const, node_step M Δ i]
  simp only [node, hΔ, smul_eq_mul]; ring

/-- For continuous `f`, continuous `φ` supported in `Icc (-M) M`, and a compact `S`, the
point-sampling Riemann sums converge to the convolution integral uniformly for `s ∈ S`. -/
theorem tendstoUniformly_riemannSum_continuous
    {f φ : ℝ → ℝ} (hf : Continuous f) (hφ : Continuous φ) {M : ℝ} (hM : 0 < M)
    (hsupp : Function.support φ ⊆ Set.Icc (-M) M) {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn (fun m s => riemannSum f φ M m s)
      (fun s => ∫ y, f (s - y) * φ y) Filter.atTop S := by
  -- The joint integrand `Φ (s, y) = f (s - y) * φ y` is continuous.
  set Φ : ℝ × ℝ → ℝ := fun p => f (p.1 - p.2) * φ p.2 with hΦ
  have hΦcont : Continuous Φ := by
    fun_prop
  -- It is uniformly continuous on the compact set `S ×ˢ Icc (-M) M`.
  have hK : IsCompact (S ×ˢ Set.Icc (-M) M) := hS.prod (isCompact_Icc)
  have hUC : UniformContinuousOn Φ (S ×ˢ Set.Icc (-M) M) :=
    hK.uniformContinuousOn_of_continuous hΦcont.continuousOn
  -- Reduce the convolution integral to an interval integral on `(-M)..M`.
  have hMM : (-M : ℝ) ≤ M := by linarith
  -- Continuity of the integrand in `y` for fixed `s` (used for interval-integrability).
  have hcont_y : ∀ s : ℝ, Continuous (fun y => f (s - y) * φ y) := by
    intro s; fun_prop
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- Choose the modulus `ε' = ε / (2 * M + 1)` and obtain `δ` from uniform continuity.
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.uniformContinuousOn_iff.mp hUC) (ε / (2 * M + 1))
    (by positivity)
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (2 * M / δ) + 1, fun m hm => ?_⟩
  intro s hs
  -- Basic facts about `m` and the cell width `Δ = 2 * M / m`.
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set Δ : ℝ := 2 * M / m with hΔdef
  have hΔpos : 0 < Δ := by rw [hΔdef]; positivity
  have hΔlt : Δ < δ := hΔdef ▸ mesh_lt hδ hm hmpos
  -- Cell left-endpoints (shared equispaced skeleton).
  set a : ℕ → ℝ := node M Δ with hadef
  have hastep : ∀ i, a (i + 1) - a i = Δ := node_step M Δ
  have ha_le : ∀ i, a i ≤ a (i + 1) := node_le M hΔpos
  have ha_lb : ∀ i, -M ≤ a i := node_lb M hΔpos
  have ha_ub : ∀ i, i ≤ m → a i ≤ M := fun i hi => node_ub hΔdef hmpos hΔpos hi
  -- The integrand `y ↦ f (s - y) * φ y` is interval-integrable on every cell.
  have hII : ∀ i, IntervalIntegrable (fun y => f (s - y) * φ y) MeasureTheory.volume
      (a i) (a (i + 1)) := fun i => (hcont_y s).intervalIntegrable _ _
  -- Express the convolution integral and the Riemann sum as sums over cells.
  have hg_sum : (∫ y, f (s - y) * φ y)
      = ∑ i ∈ Finset.range m, ∫ y in (a i)..(a (i + 1)), f (s - y) * φ y :=
    riemann_integral_eq_cell_sum hMM hΔdef hmpos hsupp s hII
  have hr_sum : riemannSum f φ M m s
      = ∑ i ∈ Finset.range m, ∫ _y in (a i)..(a (i + 1)), f (s - a i) * φ (a i) :=
    riemannSum_eq_cell_sum f φ hΔdef s
  -- Per-cell error bound.
  have hcell : ∀ i ∈ Finset.range m,
      ‖(∫ y in (a i)..(a (i + 1)), f (s - y) * φ y)
        - ∫ _y in (a i)..(a (i + 1)), f (s - a i) * φ (a i)‖ ≤ (ε / (2 * M + 1)) * Δ := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hai_mem : a i ∈ Set.Icc (-M) M := ⟨ha_lb i, ha_ub i (le_of_lt hi)⟩
    rw [← intervalIntegral.integral_sub (hII i)
      (intervalIntegrable_const)]
    have hbound : ∀ y ∈ Set.uIoc (a i) (a (i + 1)),
        ‖f (s - y) * φ y - f (s - a i) * φ (a i)‖ ≤ ε / (2 * M + 1) := by
      intro y hy
      rw [Set.uIoc_of_le (ha_le i)] at hy
      have hy_mem : y ∈ Set.Icc (-M) M :=
        ⟨le_trans (ha_lb i) (le_of_lt hy.1), le_trans hy.2 (ha_ub (i + 1) hi)⟩
      have hd : dist ((s, y) : ℝ × ℝ) (s, a i) < δ := by
        rw [Prod.dist_eq]
        simp only [dist_self]
        have : dist y (a i) ≤ Δ := by
          rw [Real.dist_eq, abs_le]
          constructor <;>
            [(have := hy.1; have := hastep i; linarith);
             (have := hy.2; have := hastep i; linarith)]
        exact lt_of_le_of_lt (by simpa using this) hΔlt
      have := hδ' (s, y) ⟨hs, hy_mem⟩ (s, a i) ⟨hs, hai_mem⟩ hd
      simp only [hΦ, Real.dist_eq] at this ⊢
      exact le_of_lt this
    calc ‖∫ y in (a i)..(a (i + 1)), (f (s - y) * φ y - f (s - a i) * φ (a i))‖
        ≤ (ε / (2 * M + 1)) * |a (i + 1) - a i| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = (ε / (2 * M + 1)) * Δ := by rw [hastep i, abs_of_pos hΔpos]
  -- Combine: total error `≤ m * (ε' * Δ) = ε' * 2M < ε`.
  rw [Real.dist_eq, hg_sum, hr_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ i ∈ Finset.range m,
        ((∫ y in (a i)..(a (i + 1)), f (s - y) * φ y)
          - ∫ _y in (a i)..(a (i + 1)), f (s - a i) * φ (a i))‖
      ≤ ∑ i ∈ Finset.range m,
          ‖(∫ y in (a i)..(a (i + 1)), f (s - y) * φ y)
            - ∫ _y in (a i)..(a (i + 1)), f (s - a i) * φ (a i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range m, (ε / (2 * M + 1)) * Δ := Finset.sum_le_sum hcell
    _ = (m : ℝ) * ((ε / (2 * M + 1)) * Δ) := by rw [Finset.sum_const, Finset.card_range]; ring
    _ = (ε / (2 * M + 1)) * (2 * M) := by
          rw [hΔdef]; field_simp
    _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [hε, hM]

private theorem exists_uniform_bound {f : ℝ → ℝ}
    (hbdd : ∀ R, ∃ C, ∀ t, |t| ≤ R → |f t| ≤ C) {M : ℝ}
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ S, ∀ y ∈ Set.Icc (-M) M, |f (s - y)| ≤ C := by
  obtain ⟨R₀, hR₀⟩ := hS.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨C, hC⟩ := hbdd (R₀ + M)
  refine ⟨max C 0, le_max_right _ _, fun s hs y hy => ?_⟩
  have hsR : |s| ≤ R₀ := by
    have := hR₀ hs
    simpa [Real.dist_eq, sub_zero] using this
  have hyM : |y| ≤ M := by
    rw [Set.mem_Icc] at hy; rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hle : |s - y| ≤ R₀ + M :=
    calc |s - y| ≤ |s| + |y| := abs_sub _ _
      _ ≤ R₀ + M := by linarith
  exact le_trans (hC _ hle) (le_max_left _ _)

private theorem uniformContinuousOn_off_disc {f : ℝ → ℝ} {A : Set ℝ}
    (hA : IsCompact A) (hdisj : Disjoint A (closure {t : ℝ | ¬ ContinuousAt f t})) :
    UniformContinuousOn f A := by
  apply hA.uniformContinuousOn_of_continuous
  intro x hx
  have hxnot : x ∉ {t : ℝ | ¬ ContinuousAt f t} := fun hmem =>
    (Set.disjoint_left.mp hdisj) hx (subset_closure hmem)
  exact (not_not.mp hxnot).continuousWithinAt

private theorem exists_cthickening_measure_lt {K : Set ℝ}
    (hK : IsCompact K) (hKnull : MeasureTheory.volume K = 0)
    {η : ENNReal} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ MeasureTheory.volume (Metric.cthickening δ₀ K) < η := by
  have htend := tendsto_measure_cthickening_of_isCompact (μ := MeasureTheory.volume) hK
  rw [hKnull] at htend
  have hev : ∀ᶠ r in nhds (0 : ℝ),
      MeasureTheory.volume (Metric.cthickening r K) < η :=
    htend.eventually (Iio_mem_nhds hη)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε / 2, by positivity, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- For an a.e.-continuous `f` (null discontinuity-closure), `y ↦ f (s - y)` is
a.e.-strongly-measurable: it is continuous on the open preimage of the continuity set, whose
complement is null. -/
private theorem aestronglyMeasurable_comp_sub {f : ℝ → ℝ}
    (hdisc : MeasureTheory.volume (closure {t : ℝ | ¬ ContinuousAt f t}) = 0) (s : ℝ) :
    MeasureTheory.AEStronglyMeasurable (fun y => f (s - y)) MeasureTheory.volume := by
  set D : Set ℝ := closure {t : ℝ | ¬ ContinuousAt f t} with hDdef
  have hDclosed : IsClosed D := isClosed_closure
  have hf_contOn : ContinuousOn f Dᶜ := by
    intro x hx
    have hxnot : x ∉ {t : ℝ | ¬ ContinuousAt f t} := fun hmem => hx (subset_closure hmem)
    exact (not_not.mp hxnot).continuousWithinAt
  have hmp : MeasureTheory.MeasurePreserving (fun t => s - t)
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.Measure.measurePreserving_sub_left MeasureTheory.volume s
  -- good set in `y`: preimage of the open `Dᶜ`
  set U : Set ℝ := (fun t => s - t) ⁻¹' Dᶜ with hUdef
  have hUopen : IsOpen U :=
    hDclosed.isOpen_compl.preimage (continuous_const.sub continuous_id)
  have hcontU : ContinuousOn (fun y => f (s - y)) U := by
    have hsub : ContinuousOn (fun y => s - y) U :=
      (continuous_const.sub continuous_id).continuousOn
    exact hf_contOn.comp hsub (fun y hy => hy)
  have hAE_U : MeasureTheory.AEStronglyMeasurable (fun y => f (s - y))
      (MeasureTheory.volume.restrict U) :=
    hcontU.aestronglyMeasurable hUopen.measurableSet
  -- bad set `Uᶜ` is null
  have hUcnull : MeasureTheory.volume Uᶜ = 0 := by
    have : Uᶜ = (fun t => s - t) ⁻¹' D := by
      rw [hUdef]; rw [Set.preimage_compl, compl_compl]
    rw [this, hmp.measure_preimage (hDclosed.measurableSet.nullMeasurableSet), hDdef, hdisc]
  have hAE_Uc : MeasureTheory.AEStronglyMeasurable (fun y => f (s - y))
      (MeasureTheory.volume.restrict Uᶜ) := by
    rw [MeasureTheory.Measure.restrict_eq_zero.mpr hUcnull]
    exact MeasureTheory.aestronglyMeasurable_zero_measure _
  have hunion : MeasureTheory.AEStronglyMeasurable (fun y => f (s - y))
      (MeasureTheory.volume.restrict (U ∪ Uᶜ)) :=
    (aestronglyMeasurable_union_iff).mpr ⟨hAE_U, hAE_Uc⟩
  rwa [Set.union_compl_self, MeasureTheory.Measure.restrict_univ] at hunion

/-- A locally bounded, a.e.-strongly-measurable composition `y ↦ f (s - y)` is interval-integrable
on every interval `p..q`. -/
private theorem intervalIntegrable_comp_sub {f : ℝ → ℝ} {s : ℝ}
    (hbdd : ∀ R, ∃ C, ∀ t, |t| ≤ R → |f t| ≤ C)
    (hAEf : MeasureTheory.AEStronglyMeasurable (fun y => f (s - y)) MeasureTheory.volume)
    (p q : ℝ) :
    IntervalIntegrable (fun y => f (s - y)) MeasureTheory.volume p q := by
  apply MeasureTheory.IntegrableOn.intervalIntegrable
  obtain ⟨Cpq, hCpq⟩ := hbdd (|s| + (|p| ⊔ |q|))
  have hfin : MeasureTheory.volume (Set.uIcc p q) ≠ ⊤ :=
    (isCompact_uIcc.measure_lt_top).ne
  apply MeasureTheory.Measure.integrableOn_of_bounded (M := Cpq) hfin hAEf
  refine (MeasureTheory.ae_restrict_iff' measurableSet_uIcc).mpr (Filter.Eventually.of_forall ?_)
  intro y hy
  rw [Set.uIcc_eq_union, Set.mem_union, Set.mem_Icc, Set.mem_Icc] at hy
  have hyb : |y| ≤ |p| ⊔ |q| := by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le_max_abs_abs h1 h2
    · exact (abs_le_max_abs_abs h1 h2).trans_eq (max_comm _ _)
  have : |s - y| ≤ |s| + (|p| ⊔ |q|) :=
    calc |s - y| ≤ |s| + |y| := abs_sub _ _
      _ ≤ |s| + (|p| ⊔ |q|) := by linarith
  exact hCpq _ this

/-- **Per-cell split bound.** Splits the cell integrand error
`f(s-y)·φ(y) - f(s-aᵢ)·φ(aᵢ) = f(s-y)·(φ(y)-φ(aᵢ)) + (f(s-y)-f(s-aᵢ))·φ(aᵢ)` into a φ-variation
term (uniform continuity of `φ`, uniform bound on `f`) and an `f`-variation term: bounded by the
`f`-modulus on a **good** cell (where every `s-y` avoids `thickening (δ₀/2) K`, hence lies in `A`),
or crudely by `2C` on a **bad** cell. -/
private theorem cell_error_split_bound {f φ : ℝ → ℝ} {M Δ δ_f δ_φ δ₀ B C ε s : ℝ} {m i : ℕ}
    {J A K : Set ℝ} (hφ : Continuous φ) (hM : 0 < M) (hε : 0 < ε)
    (hi : i < m) (hΔ : Δ = 2 * M / m) (hmpos : (0 : ℝ) < m) (hΔpos : 0 < Δ)
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hΔlt_f : Δ < δ_f) (hΔlt_φ : Δ < δ_φ)
    (hCbd : ∀ y ∈ Set.Icc (-M) M, |f (s - y)| ≤ C)
    (hBbd : ∀ y ∈ Set.Icc (-M) M, |φ y| ≤ B)
    (hsy_mem : ∀ y ∈ Set.Icc (-M) M, s - y ∈ J)
    (hδ_f' : ∀ x ∈ A, ∀ y ∈ A, dist x y < δ_f → dist (f x) (f y) < ε / (3 * (B * (2 * M) + 1)))
    (hδ_φ' : ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, dist x y < δ_φ →
      dist (φ x) (φ y) < ε / (3 * (C * (2 * M) + 1)))
    (hIIf : ∀ p q : ℝ, IntervalIntegrable (fun y => f (s - y)) MeasureTheory.volume p q)
    (hAdef : A = J \ Metric.thickening (δ₀ / 2) K)
    (P : Prop) [Decidable P]
    (hP : P ↔ ∀ y ∈ Set.Icc (node M Δ i) (node M Δ (i + 1)),
      s - y ∉ Metric.thickening (δ₀ / 2) K) :
    ‖(∫ y in (node M Δ i)..(node M Δ (i + 1)), f (s - y) * φ y)
        - ∫ _y in (node M Δ i)..(node M Δ (i + 1)), f (s - node M Δ i) * φ (node M Δ i)‖
      ≤ C * (ε / (3 * (C * (2 * M) + 1))) * Δ
        + B * (if P then ε / (3 * (B * (2 * M) + 1)) else 2 * C) * Δ := by
  set a : ℕ → ℝ := node M Δ with hadef
  have hastep : ∀ i, a (i + 1) - a i = Δ := node_step M Δ
  have ha_le : ∀ i, a i ≤ a (i + 1) := node_le M hΔpos
  have ha_lb : ∀ i, -M ≤ a i := node_lb M hΔpos
  have ha_ub : ∀ i, i ≤ m → a i ≤ M := fun i hi => node_ub hΔ hmpos hΔpos hi
  have hai_mem : a i ∈ Set.Icc (-M) M := ⟨ha_lb i, ha_ub i (le_of_lt hi)⟩
  have hII1 : IntervalIntegrable (fun y => f (s - y) * (φ y - φ (a i)))
      MeasureTheory.volume (a i) (a (i + 1)) :=
    (hIIf (a i) (a (i + 1))).mul_continuousOn (by fun_prop)
  have hII2 : IntervalIntegrable (fun y => (f (s - y) - f (s - a i)) * φ (a i))
      MeasureTheory.volume (a i) (a (i + 1)) :=
    ((hIIf (a i) (a (i + 1))).sub intervalIntegrable_const).mul_continuousOn (by fun_prop)
  rw [← intervalIntegral.integral_sub
    ((hIIf (a i) (a (i + 1))).mul_continuousOn (by fun_prop)) intervalIntegrable_const]
  have hsplit : ∀ y, f (s - y) * φ y - f (s - a i) * φ (a i)
      = f (s - y) * (φ y - φ (a i)) + (f (s - y) - f (s - a i)) * φ (a i) := by
    intro y; ring
  rw [show (fun y => f (s - y) * φ y - f (s - a i) * φ (a i))
      = (fun y => f (s - y) * (φ y - φ (a i)) + (f (s - y) - f (s - a i)) * φ (a i))
    from funext hsplit]
  rw [intervalIntegral.integral_add hII1 hII2]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · -- φ-variation term
    have hbnd : ∀ y ∈ Set.uIoc (a i) (a (i + 1)),
        ‖f (s - y) * (φ y - φ (a i))‖ ≤ C * (ε / (3 * (C * (2 * M) + 1))) := by
      intro y hy
      rw [Set.uIoc_of_le (ha_le i)] at hy
      have hy_mem : y ∈ Set.Icc (-M) M :=
        ⟨le_trans (ha_lb i) (le_of_lt hy.1), le_trans hy.2 (ha_ub (i + 1) hi)⟩
      have hfb : |f (s - y)| ≤ C := hCbd y hy_mem
      have hdyai : dist y (a i) < δ_φ := by
        rw [Real.dist_eq]
        have hle : |y - a i| ≤ Δ := by
          rw [abs_le]; have := hastep i
          constructor <;> [linarith [hy.1]; linarith [hy.2]]
        exact lt_of_le_of_lt hle hΔlt_φ
      have hφb : |φ y - φ (a i)| ≤ ε / (3 * (C * (2 * M) + 1)) := by
        have := hδ_φ' y hy_mem (a i) hai_mem hdyai
        rw [Real.dist_eq] at this; linarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hfb hφb (abs_nonneg _) hC0
    calc ‖∫ y in (a i)..(a (i + 1)), f (s - y) * (φ y - φ (a i))‖
        ≤ C * (ε / (3 * (C * (2 * M) + 1))) * |a (i + 1) - a i| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbnd
      _ = C * (ε / (3 * (C * (2 * M) + 1))) * Δ := by rw [hastep i, abs_of_pos hΔpos]
  · -- f-variation term
    have hφai : |φ (a i)| ≤ B := hBbd _ hai_mem
    by_cases hg : P
    · -- good cell: use uniform continuity of `f` on `A`
      rw [if_pos hg]
      have hgood := hP.mp hg
      have hbnd : ∀ y ∈ Set.uIoc (a i) (a (i + 1)),
          ‖(f (s - y) - f (s - a i)) * φ (a i)‖
            ≤ B * (ε / (3 * (B * (2 * M) + 1))) := by
        intro y hy
        rw [Set.uIoc_of_le (ha_le i)] at hy
        have hy_mem : y ∈ Set.Icc (a i) (a (i + 1)) := ⟨le_of_lt hy.1, hy.2⟩
        have hy_mem' : y ∈ Set.Icc (-M) M :=
          ⟨le_trans (ha_lb i) (le_of_lt hy.1), le_trans hy.2 (ha_ub (i + 1) hi)⟩
        have hsyJ : s - y ∈ J := hsy_mem y hy_mem'
        have hsaJ : s - a i ∈ J := hsy_mem (a i) hai_mem
        have hsyA : s - y ∈ A := hAdef ▸ ⟨hsyJ, hgood y hy_mem⟩
        have haiInCell : a i ∈ Set.Icc (a i) (a (i + 1)) := ⟨le_refl _, ha_le i⟩
        have hsaA : s - a i ∈ A := hAdef ▸ ⟨hsaJ, hgood (a i) haiInCell⟩
        have hdist : dist (s - y) (s - a i) < δ_f := by
          rw [Real.dist_eq]
          have heq : |(s - y) - (s - a i)| = |a i - y| := by ring_nf
          rw [heq]
          have hle : |a i - y| ≤ Δ := by
            rw [abs_le]; have := hastep i
            constructor <;> [linarith [hy.2]; linarith [hy.1]]
          exact lt_of_le_of_lt hle hΔlt_f
        have hfd : |f (s - y) - f (s - a i)| ≤ ε / (3 * (B * (2 * M) + 1)) := by
          have := hδ_f' (s - y) hsyA (s - a i) hsaA hdist
          rw [Real.dist_eq] at this; linarith
        rw [Real.norm_eq_abs, abs_mul]
        calc |f (s - y) - f (s - a i)| * |φ (a i)|
            ≤ (ε / (3 * (B * (2 * M) + 1))) * B :=
              mul_le_mul hfd hφai (abs_nonneg _) (by positivity)
          _ = B * (ε / (3 * (B * (2 * M) + 1))) := by ring
      calc ‖∫ y in (a i)..(a (i + 1)), (f (s - y) - f (s - a i)) * φ (a i)‖
          ≤ B * (ε / (3 * (B * (2 * M) + 1))) * |a (i + 1) - a i| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbnd
        _ = B * (ε / (3 * (B * (2 * M) + 1))) * Δ := by rw [hastep i, abs_of_pos hΔpos]
    · -- bad cell: crude bound `2C`
      rw [if_neg hg]
      have hbnd : ∀ y ∈ Set.uIoc (a i) (a (i + 1)),
          ‖(f (s - y) - f (s - a i)) * φ (a i)‖ ≤ B * (2 * C) := by
        intro y hy
        rw [Set.uIoc_of_le (ha_le i)] at hy
        have hy_mem' : y ∈ Set.Icc (-M) M :=
          ⟨le_trans (ha_lb i) (le_of_lt hy.1), le_trans hy.2 (ha_ub (i + 1) hi)⟩
        have hfy : |f (s - y)| ≤ C := hCbd y hy_mem'
        have hfai : |f (s - a i)| ≤ C := hCbd (a i) hai_mem
        have hfd : |f (s - y) - f (s - a i)| ≤ 2 * C :=
          le_trans (abs_sub _ _) (by linarith)
        rw [Real.norm_eq_abs, abs_mul]
        calc |f (s - y) - f (s - a i)| * |φ (a i)|
            ≤ (2 * C) * B := mul_le_mul hfd hφai (abs_nonneg _) (by positivity)
          _ = B * (2 * C) := by ring
      calc ‖∫ y in (a i)..(a (i + 1)), (f (s - y) - f (s - a i)) * φ (a i)‖
          ≤ B * (2 * C) * |a (i + 1) - a i| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbnd
        _ = B * (2 * C) * Δ := by rw [hastep i, abs_of_pos hΔpos]

/-- **Bad-cell measure bound.** If every bad image cell `(s - ·) '' Ioc (node i) (node (i+1))`
lies in `Metric.cthickening δ₀ K`, whose volume is `< ENNReal.ofReal val`, then the bad cells have
total length below `val`: `Bad.card * Δ ≤ val`. The half-open cells are pairwise (a.e.) disjoint and
each has volume `Δ`, so the union has volume `Bad.card · Δ`, dominated by the thickening. -/
private theorem bad_card_measure_bound {M Δ δ₀ val : ℝ} {K : Set ℝ} {s : ℝ}
    (hval : 0 < val)
    (hδ₀meas : MeasureTheory.volume (Metric.cthickening δ₀ K) < ENNReal.ofReal val)
    (Bad : Finset ℕ)
    (hbad_sub : ∀ i ∈ Bad, (fun y => s - y) '' Set.Ioc (node M Δ i) (node M Δ (i + 1))
      ⊆ Metric.cthickening δ₀ K)
    (ha_mono : ∀ i j : ℕ, i ≤ j → node M Δ i ≤ node M Δ j) :
    (Bad.card : ℝ) * Δ ≤ val := by
  set Cell : ℕ → Set ℝ := fun i => Set.Ioc (node M Δ i) (node M Δ (i + 1)) with hCelldef
  have hmp : MeasureTheory.MeasurePreserving (fun t => s - t)
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.Measure.measurePreserving_sub_left MeasureTheory.volume s
  have hunion_le : MeasureTheory.volume (⋃ i ∈ Bad, Cell i)
      ≤ MeasureTheory.volume (Metric.cthickening δ₀ K) := by
    have hsub : (⋃ i ∈ Bad, Cell i)
        ⊆ (fun y => s - y) ⁻¹' (Metric.cthickening δ₀ K) := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨i, hiBad, hyCell⟩ := hy
      exact hbad_sub i hiBad ⟨y, hyCell, rfl⟩
    calc MeasureTheory.volume (⋃ i ∈ Bad, Cell i)
        ≤ MeasureTheory.volume ((fun y => s - y) ⁻¹' (Metric.cthickening δ₀ K)) :=
          measure_mono hsub
      _ = MeasureTheory.volume (Metric.cthickening δ₀ K) :=
          hmp.measure_preimage Metric.isClosed_cthickening.measurableSet.nullMeasurableSet
  have hcell_meas : ∀ i, MeasureTheory.volume (Cell i) = ENNReal.ofReal Δ := by
    intro i; rw [hCelldef]; simp only [Real.volume_Ioc, node_step M Δ i]
  have hdisjBad : (↑Bad : Set ℕ).Pairwise
      (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) Cell) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · have hle : node M Δ (i + 1) ≤ node M Δ j := ha_mono _ _ h
      refine Disjoint.aedisjoint ?_
      simp only [hCelldef]
      exact Set.Ioc_disjoint_Ioc.mpr
        (le_trans (min_le_left _ _) (le_trans hle (le_max_right _ _)))
    · have hle : node M Δ (j + 1) ≤ node M Δ i := ha_mono _ _ h
      refine Disjoint.aedisjoint ?_
      simp only [hCelldef]
      exact Set.Ioc_disjoint_Ioc.mpr
        (le_trans (min_le_right _ _) (le_trans hle (le_max_left _ _)))
  have hbiUnion : MeasureTheory.volume (⋃ i ∈ Bad, Cell i)
      = (Bad.card : ENNReal) * ENNReal.ofReal Δ := by
    rw [MeasureTheory.measure_biUnion_finset₀ hdisjBad
      (fun i _ => (measurableSet_Ioc).nullMeasurableSet)]
    simp only [hcell_meas, Finset.sum_const, nsmul_eq_mul]
  have hlt : (Bad.card : ENNReal) * ENNReal.ofReal Δ < ENNReal.ofReal val := by
    rw [← hbiUnion]; exact lt_of_le_of_lt hunion_le hδ₀meas
  have hofr : ENNReal.ofReal ((Bad.card : ℝ) * Δ) < ENNReal.ofReal val := by
    rw [ENNReal.ofReal_mul (by positivity)]; simpa using hlt
  linarith [(ENNReal.ofReal_lt_ofReal_iff hval).mp hofr]

/-- Same uniform Riemann-sum convergence as `tendstoUniformly_riemannSum_continuous`, but for `f`
only **locally bounded and a.e. continuous** (`volume (closure {t | ¬ ContinuousAt f t}) = 0`).
The null discontinuity set controls the cells straddling discontinuities (Lebesgue's criterion).

Proved by the classical good/bad-cell argument. Splitting the per-cell integrand error
`f(s-y)·φ(y) - f(s-yᵢ)·φ(yᵢ) = f(s-y)·(φ(y)-φ(yᵢ)) + (f(s-y)-f(s-yᵢ))·φ(yᵢ)` gives two terms.
The **φ-variation** term is bounded by uniform continuity of `φ` on the compact `Icc (-M) M` and the
uniform bound on `f` from `hbdd` (`exists_uniform_bound`). For the **f-variation** term, let
`K = closure {t | ¬ ContinuousAt f t} ∩ J` for the fixed compact window
`J = Icc (sInf S - M) (sSup S + M)` holding every `s - y`; `K` is compact and null. Cells split
into **good** cells (off `Metric.thickening (δ₀/2) K`, lying in the compact
`J \ thickening (δ₀/2) K` where `f` is uniformly continuous, via `uniformContinuousOn_off_disc`)
and **bad** cells (whose image cells lie in `Metric.cthickening δ₀ K`, of total measure `< η` by
`exists_cthickening_measure_lt` / `tendsto_measure_cthickening_of_isCompact`). Since `K` and `δ₀`
are independent of `s`, all three ε/3 budgets are uniform in `s ∈ S`. No analytic-set or
measurable-selection infrastructure is needed (the earlier oscillation-supremum and `BoxIntegral`
routes that needed it are avoided entirely). -/
theorem tendstoUniformly_riemannSum_aeContinuous
    {f φ : ℝ → ℝ} (hbdd : ∀ R, ∃ C, ∀ t, |t| ≤ R → |f t| ≤ C)
    (hdisc : MeasureTheory.volume (closure {t : ℝ | ¬ ContinuousAt f t}) = 0)
    (hφ : Continuous φ) {M : ℝ} (hM : 0 < M)
    (hsupp : Function.support φ ⊆ Set.Icc (-M) M) {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn (fun m s => riemannSum f φ M m s)
      (fun s => ∫ y, f (s - y) * φ y) Filter.atTop S := by
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · subst hSe; simp [TendstoUniformlyOn]
  have hMM : (-M : ℝ) ≤ M := by linarith
  -- bound on φ over the compact `Icc (-M) M`
  obtain ⟨B, hB0, hBbd⟩ :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Set.Icc (-M) M, |φ y| ≤ B := by
    obtain ⟨x, _, hx⟩ := (isCompact_Icc).exists_isMaxOn
      (Set.nonempty_Icc.mpr hMM) (continuous_abs.comp hφ).continuousOn
    exact ⟨|φ x|, abs_nonneg _, fun y hy => hx hy⟩
  -- uniform bound on `f (s - y)` for `s ∈ S`, `y ∈ Icc (-M) M`
  obtain ⟨C, hC0, hCbd⟩ := exists_uniform_bound (M := M) hbdd hS
  -- The discontinuity-closure `D` is null.
  set D : Set ℝ := closure {t : ℝ | ¬ ContinuousAt f t} with hDdef
  have hDclosed : IsClosed D := isClosed_closure
  -- For fixed `s`, `fun y => f (s - y)` is a.e.-strongly-measurable.
  have hAEf : ∀ s : ℝ, MeasureTheory.AEStronglyMeasurable
      (fun y => f (s - y)) MeasureTheory.volume := fun s =>
    aestronglyMeasurable_comp_sub hdisc s
  -- compact window `J` containing all evaluation points `s - y`
  set J : Set ℝ := Set.Icc (sInf S - M) (sSup S + M) with hJdef
  have hJcompact : IsCompact J := isCompact_Icc
  have hsy_mem : ∀ s ∈ S, ∀ y ∈ Set.Icc (-M) M, s - y ∈ J := by
    intro s hs y hy
    have hsl : sInf S ≤ s := csInf_le hS.bddBelow hs
    have hsu : s ≤ sSup S := le_csSup hS.bddAbove hs
    rw [Set.mem_Icc] at hy ⊢
    constructor <;> [linarith [hy.2]; linarith [hy.1]]
  -- the relevant (compact) part of the discontinuity set
  set K : Set ℝ := D ∩ J with hKdef
  have hKcompact : IsCompact K := hJcompact.inter_left hDclosed
  have hKnull : MeasureTheory.volume K = 0 :=
    measure_mono_null Set.inter_subset_left (hDdef ▸ hdisc)
  -- uniform continuity of φ on `Icc (-M) M`
  have hφUC : UniformContinuousOn φ (Set.Icc (-M) M) :=
    (isCompact_Icc).uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- bad-cell budget `η`
  set η : ENNReal := ENNReal.ofReal (ε / (3 * (2 * B * C + 1))) with hηdef
  have hηpos : 0 < η := by
    rw [hηdef, ENNReal.ofReal_pos]; positivity
  obtain ⟨δ₀, hδ₀pos, hδ₀meas⟩ := exists_cthickening_measure_lt hKcompact hKnull hηpos
  -- compact complement where `f` is uniformly continuous
  set A : Set ℝ := J \ Metric.thickening (δ₀ / 2) K with hAdef
  have hAcompact : IsCompact A := hJcompact.diff Metric.isOpen_thickening
  have hAdisj : Disjoint A D := by
    rw [Set.disjoint_left]
    intro u huA huD
    have huK : u ∈ K := ⟨huD, huA.1⟩
    exact huA.2 (Metric.self_subset_thickening (by positivity) K huK)
  have hfUC : UniformContinuousOn f A := uniformContinuousOn_off_disc hAcompact hAdisj
  -- f-modulus `δ_f`
  obtain ⟨δ_f, hδ_f, hδ_f'⟩ := (Metric.uniformContinuousOn_iff.mp hfUC)
    (ε / (3 * (B * (2 * M) + 1))) (by positivity)
  -- φ-modulus `δ_φ`
  obtain ⟨δ_φ, hδ_φ, hδ_φ'⟩ := (Metric.uniformContinuousOn_iff.mp hφUC)
    (ε / (3 * (C * (2 * M) + 1))) (by positivity)
  -- common cell-width threshold
  set R : ℝ := min δ_f (min δ_φ (δ₀ / 2)) with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]; refine lt_min hδ_f (lt_min hδ_φ ?_); positivity
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (2 * M / R) + 1, fun m hm => ?_⟩
  intro s hs
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set Δ : ℝ := 2 * M / m with hΔdef
  have hΔpos : 0 < Δ := by rw [hΔdef]; positivity
  have hΔltR : Δ < R := hΔdef ▸ mesh_lt hRpos hm hmpos
  have hΔlt_f : Δ < δ_f := lt_of_lt_of_le hΔltR (min_le_left _ _)
  have hΔlt_φ : Δ < δ_φ :=
    lt_of_lt_of_le hΔltR (le_trans (min_le_right _ _) (min_le_left _ _))
  have hΔlt_δ₀ : Δ < δ₀ / 2 :=
    lt_of_lt_of_le hΔltR (le_trans (min_le_right _ _) (min_le_right _ _))
  -- `y ↦ f (s - y)` is interval-integrable on every interval (bounded + a.e. measurable).
  have hIIf : ∀ p q : ℝ, IntervalIntegrable (fun y => f (s - y)) MeasureTheory.volume p q :=
    fun p q => intervalIntegrable_comp_sub hbdd (hAEf s) p q
  -- Cell left-endpoints (shared equispaced skeleton).
  set a : ℕ → ℝ := node M Δ with hadef
  have hastep : ∀ i, a (i + 1) - a i = Δ := node_step M Δ
  have ha_le : ∀ i, a i ≤ a (i + 1) := node_le M hΔpos
  have ha_lb : ∀ i, -M ≤ a i := node_lb M hΔpos
  have ha_ub : ∀ i, i ≤ m → a i ≤ M := fun i hi => node_ub hΔdef hmpos hΔpos hi
  -- interval-integrability of the full integrand on each cell
  have hII : ∀ i, IntervalIntegrable (fun y => f (s - y) * φ y) MeasureTheory.volume
      (a i) (a (i + 1)) := fun i => (hIIf (a i) (a (i + 1))).mul_continuousOn hφ.continuousOn
  -- Express the convolution integral and the Riemann sum as sums over cells.
  have hg_sum : (∫ y, f (s - y) * φ y)
      = ∑ i ∈ Finset.range m, ∫ y in (a i)..(a (i + 1)), f (s - y) * φ y :=
    riemann_integral_eq_cell_sum hMM hΔdef hmpos hsupp s hII
  have hr_sum : riemannSum f φ M m s
      = ∑ i ∈ Finset.range m, ∫ _y in (a i)..(a (i + 1)), f (s - a i) * φ (a i) :=
    riemannSum_eq_cell_sum f φ hΔdef s
  classical
  -- "good" cell: every evaluation point `s - y` (and `s - a i`) avoids the thickening.
  set good : ℕ → Prop := fun i =>
    ∀ y ∈ Set.Icc (a i) (a (i + 1)), s - y ∉ Metric.thickening (δ₀ / 2) K with hgooddef
  -- per-cell bound, splitting the integrand into a φ-variation and an f-variation term
  have hcell : ∀ i ∈ Finset.range m,
      ‖(∫ y in (a i)..(a (i + 1)), f (s - y) * φ y)
        - ∫ _y in (a i)..(a (i + 1)), f (s - a i) * φ (a i)‖
        ≤ C * (ε / (3 * (C * (2 * M) + 1))) * Δ
          + B * (if good i then ε / (3 * (B * (2 * M) + 1)) else 2 * C) * Δ := fun i hi =>
    cell_error_split_bound hφ hM hε (Finset.mem_range.mp hi) hΔdef hmpos hΔpos hB0 hC0
      hΔlt_f hΔlt_φ (fun y hy => hCbd s hs y hy) hBbd (fun y hy => hsy_mem s hs y hy)
      hδ_f' hδ_φ' hIIf hAdef (good i) Iff.rfl
  have ha_mono : ∀ i j : ℕ, i ≤ j → a i ≤ a j := fun i j hij => node_mono M hΔpos hij
  -- The set of "bad" cells.
  set Bad : Finset ℕ := (Finset.range m).filter (fun i => ¬ good i) with hBaddef
  -- Image cells in `u = s - y` space (half-open, hence genuinely disjoint).
  set Cell : ℕ → Set ℝ := fun i => Set.Ioc (a i) (a (i + 1)) with hCelldef
  -- Containment of bad image cells in the closed thickening of radius `δ₀`.
  have hbad_sub : ∀ i ∈ Bad,
      (fun y => s - y) '' Cell i ⊆ Metric.cthickening δ₀ K := by
    intro i hi u hu
    obtain ⟨y, hyCell, rfl⟩ := hu
    rw [hBaddef, Finset.mem_filter] at hi
    have hnotgood : ¬ good i := hi.2
    rw [hgooddef] at hnotgood
    simp only [not_forall, not_not, exists_prop] at hnotgood
    obtain ⟨y₀, hy₀mem, hy₀thick⟩ := hnotgood
    rw [hCelldef] at hyCell
    have hyIcc : y ∈ Set.Icc (a i) (a (i + 1)) := ⟨le_of_lt hyCell.1, hyCell.2⟩
    -- `s - y₀` is within `δ₀/2` of `K`
    rw [Metric.mem_thickening_iff_infEDist_lt] at hy₀thick
    rw [Metric.mem_cthickening_iff]
    -- triangle inequality on `infEDist`
    calc Metric.infEDist (s - y) K
        ≤ Metric.infEDist (s - y₀) K + edist (s - y) (s - y₀) :=
          Metric.infEDist_le_infEDist_add_edist
      _ ≤ ENNReal.ofReal (δ₀ / 2) + ENNReal.ofReal Δ := by
          refine add_le_add hy₀thick.le ?_
          rw [edist_dist, Real.dist_eq]
          apply ENNReal.ofReal_le_ofReal
          have heq : |(s - y) - (s - y₀)| = |y₀ - y| := by ring_nf
          rw [heq, abs_le]
          have h1 := hyIcc.1; have h2 := hyIcc.2
          have h3 := hy₀mem.1; have h4 := hy₀mem.2
          have := hastep i
          constructor <;> linarith
      _ ≤ ENNReal.ofReal δ₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (le_of_lt hΔpos)]
          apply ENNReal.ofReal_le_ofReal; linarith
  -- The bad cells have total length below the budget `ε / (3 * (2 * B * C + 1))`.
  have hbadcard : (Bad.card : ℝ) * Δ ≤ ε / (3 * (2 * B * C + 1)) :=
    bad_card_measure_bound (by positivity) (hηdef ▸ hδ₀meas) Bad hbad_sub ha_mono
  -- Assemble the three budgets.
  rw [Real.dist_eq, hg_sum, hr_sum, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  -- per-cell: dominate by φ-budget + good-budget + bad-indicator
  have hcell' : ∀ i ∈ Finset.range m,
      ‖(∫ y in (a i)..(a (i + 1)), f (s - y) * φ y)
        - ∫ _y in (a i)..(a (i + 1)), f (s - a i) * φ (a i)‖
        ≤ C * (ε / (3 * (C * (2 * M) + 1))) * Δ + B * (ε / (3 * (B * (2 * M) + 1))) * Δ
          + (if ¬ good i then 2 * B * C * Δ else 0) := by
    intro i hi
    refine le_trans (hcell i hi) ?_
    by_cases hg : good i
    · rw [if_pos hg, if_neg (not_not.mpr hg)]; simp only [add_zero]
      exact le_of_eq (by ring)
    · rw [if_neg hg, if_pos (by exact hg)]
      have hgood_nonneg : 0 ≤ B * (ε / (3 * (B * (2 * M) + 1))) * Δ := by positivity
      have : B * (2 * C) * Δ = 2 * B * C * Δ := by ring
      linarith
  refine lt_of_le_of_lt (le_trans (norm_sum_le _ _) (Finset.sum_le_sum hcell')) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- evaluate the three sums
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  rw [← Finset.sum_filter]
  have hbadsum : ∑ _i ∈ Bad, 2 * B * C * Δ = 2 * B * C * ((Bad.card : ℝ) * Δ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hbadsum]
  -- the `m * Δ = 2 * M` telescoping identity
  have hmΔ : (m : ℝ) * Δ = 2 * M := by rw [hΔdef]; field_simp
  -- φ-budget ≤ ε/3
  have hφbud : (m : ℝ) * (C * (ε / (3 * (C * (2 * M) + 1))) * Δ) ≤ ε / 3 := by
    have : (m : ℝ) * (C * (ε / (3 * (C * (2 * M) + 1))) * Δ)
        = C * (2 * M) / (3 * (C * (2 * M) + 1)) * ε := by
      rw [show (m : ℝ) * (C * (ε / (3 * (C * (2 * M) + 1))) * Δ)
        = C * ((m : ℝ) * Δ) * ε / (3 * (C * (2 * M) + 1)) by ring, hmΔ]; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hCM : 0 ≤ C * (2 * M) := by positivity
    nlinarith [hε, hCM]
  -- good-budget ≤ ε/3
  have hgbud : (m : ℝ) * (B * (ε / (3 * (B * (2 * M) + 1))) * Δ) ≤ ε / 3 := by
    have : (m : ℝ) * (B * (ε / (3 * (B * (2 * M) + 1))) * Δ)
        = B * (2 * M) / (3 * (B * (2 * M) + 1)) * ε := by
      rw [show (m : ℝ) * (B * (ε / (3 * (B * (2 * M) + 1))) * Δ)
        = B * ((m : ℝ) * Δ) * ε / (3 * (B * (2 * M) + 1)) by ring, hmΔ]; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hBM : 0 ≤ B * (2 * M) := by positivity
    nlinarith [hε, hBM]
  -- bad-budget < ε/3
  have hbbud : 2 * B * C * ((Bad.card : ℝ) * Δ) < ε / 3 := by
    have h2bc : 0 ≤ 2 * B * C := by positivity
    have hkey : 2 * B * C * ((Bad.card : ℝ) * Δ)
        ≤ 2 * B * C * (ε / (3 * (2 * B * C + 1))) :=
      mul_le_mul_of_nonneg_left hbadcard h2bc
    refine lt_of_le_of_lt hkey ?_
    rw [show 2 * B * C * (ε / (3 * (2 * B * C + 1)))
      = (2 * B * C) * ε / (3 * (2 * B * C + 1)) by ring]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hε, h2bc]
  -- combine the three budgets: total < ε
  calc (m : ℝ) * (C * (ε / (3 * (C * (2 * M) + 1))) * Δ)
        + (m : ℝ) * (B * (ε / (3 * (B * (2 * M) + 1))) * Δ)
        + 2 * B * C * ((Bad.card : ℝ) * Δ)
      < ε / 3 + ε / 3 + ε / 3 :=
        add_lt_add_of_le_of_lt (add_le_add hφbud hgbud) hbbud
    _ = ε := by ring

end UniformRiemannConvolution
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/


/-! # Iterated derivative of a convolution (smooth, compactly-supported left factor).
Intended Mathlib home: `Mathlib/Analysis/Calculus/ContDiff/Convolution`
(confirm with maintainers). -/

namespace ConvolutionIteratedDeriv

open MeasureTheory

open scoped ContDiff

/-- For a `C^∞` compactly-supported `f` and a locally integrable `g`, the `n`-th derivative of the
real convolution `f ⋆ g` (with scalar multiplication) is the convolution of `f`'s `n`-th derivative
with `g`. (Differentiation falls on the smooth factor.) -/
theorem iteratedDeriv_convolution_left {f g : ℝ → ℝ} (n : ℕ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hg : LocallyIntegrable g volume) :
    iteratedDeriv n (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume)
      = convolution (iteratedDeriv n f) g (ContinuousLinearMap.mul ℝ ℝ) volume := by
  -- Each iterated derivative of `f` is again `C^∞` with compact support.
  have hsmooth : ∀ m, ContDiff ℝ ∞ (iteratedDeriv m f) := by
    intro m
    rw [iteratedDeriv_eq_iterate]
    exact hf.iterate_deriv m
  have hsupp : ∀ m, HasCompactSupport (iteratedDeriv m f) := by
    intro m
    induction m with
    | zero => rwa [iteratedDeriv_zero]
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => rw [iteratedDeriv_zero, iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    -- `deriv (convolution (iteratedDeriv k f) g …) = convolution (deriv (iteratedDeriv k f)) g …`.
    have hderiv : deriv (convolution (iteratedDeriv k f) g (ContinuousLinearMap.mul ℝ ℝ) volume)
        = convolution (deriv (iteratedDeriv k f)) g (ContinuousLinearMap.mul ℝ ℝ) volume := by
      funext x
      exact (HasCompactSupport.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
        (hsupp k) ((hsmooth k).of_le (by exact_mod_cast le_top)) hg x).deriv
    rw [hderiv, iteratedDeriv_succ]

end ConvolutionIteratedDeriv
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/


/-! # A smooth compactly-supported function with vanishing moments is an iterated derivative
of a smooth compactly-supported function.
Intended Mathlib home: `Mathlib/Analysis/Calculus/BumpFunction/…` (confirm with maintainers). -/


namespace SmoothCompactAntideriv

open MeasureTheory

open scoped ContDiff

/-- The indefinite integral `∫_{-∞}^x h`. -/
noncomputable def antideriv (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Set.Iic x, h y

/-- For `h` continuous and integrable on every `Iic`, the indefinite integral has derivative `h`. -/
private lemma hasDerivAt_antideriv {h : ℝ → ℝ} (hh : Continuous h)
    (hint : ∀ x : ℝ, IntegrableOn h (Set.Iic x)) (x : ℝ) :
    HasDerivAt (antideriv h) (h x) x := by
  have hfun : antideriv h = fun u => (∫ y in Set.Iic x, h y) + ∫ y in x..u, h y := by
    funext u
    rw [antideriv, ← intervalIntegral.integral_Iic_sub_Iic (hint x) (hint u)]; ring
  rw [hfun]
  have hftc : HasDerivAt (fun u => ∫ y in x..u, h y) (h x) x :=
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable x x)
      (hh.stronglyMeasurableAtFilter volume (nhds x)) hh.continuousAt
  have hsum := (hasDerivAt_const x (∫ y in Set.Iic x, h y)).add hftc
  rw [zero_add] at hsum
  exact hsum

/-- A continuous compactly-supported function is integrable on every `Set.Iic x`. -/
private lemma integrableOn_Iic_of_compactSupport {h : ℝ → ℝ} (hh : Continuous h)
    (hhc : HasCompactSupport h) (x : ℝ) : IntegrableOn h (Set.Iic x) := by
  exact (hh.integrable_of_hasCompactSupport hhc).integrableOn

/-- The indefinite integral of a `C^∞` compactly-supported `h` is `C^∞`. -/
private lemma contDiff_antideriv {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) : ContDiff ℝ ∞ (antideriv h) := by
  have hcont : Continuous h := hh.continuous
  have hint := integrableOn_Iic_of_compactSupport hcont hhc
  have hderiv : ∀ x, HasDerivAt (antideriv h) (h x) x :=
    fun x => hasDerivAt_antideriv hcont hint x
  have hdiff : Differentiable ℝ (antideriv h) := fun x => (hderiv x).differentiableAt
  have hderiveq : deriv (antideriv h) = h := by
    funext x; exact (hderiv x).deriv
  rw [contDiff_infty_iff_deriv]
  exact ⟨hdiff, by rw [hderiveq]; exact hh⟩

/-- If `h` is continuous, compactly supported and has integral zero, then its indefinite
integral is compactly supported. -/
private lemma hasCompactSupport_antideriv {h : ℝ → ℝ}
    (hhc : HasCompactSupport h) (hint : ∫ y, h y = 0) :
    HasCompactSupport (antideriv h) := by
  -- The support of `h` is bounded: `tsupport h ⊆ Icc a b`.
  obtain ⟨a, b, hab⟩ :=
    bddBelow_bddAbove_iff_subset_Icc.1 ⟨hhc.bddBelow, hhc.bddAbove⟩
  -- `h` vanishes off `Icc a b`.
  have hzero : ∀ y, y ∉ Set.Icc a b → h y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun hmem => hy (hab hmem))
  -- `antideriv h` vanishes off `Icc a b`, so it is compactly supported.
  apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
  intro x hx
  rw [antideriv]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hlo | hhi
  · -- `x < a`: the integrand is zero on all of `Iic x`.
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact hzero y (fun hmem => absurd (le_trans hmem.1 hy) (not_le.2 hlo))
  · -- `x > b`: the integral over `Iic x` equals the full integral, which is zero.
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero, hint]
    intro y hy
    exact hzero y (fun hmem => hy (le_trans hmem.2 hhi.le))

/-- `deriv (antideriv g) = g` pointwise, for `g` continuous and compactly supported. -/
private lemma deriv_antideriv_eq {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) : deriv (antideriv g) = g := by
  funext x
  exact (hasDerivAt_antideriv hg
    (integrableOn_Iic_of_compactSupport hg hgc) x).deriv

/-- **Moment shift under integration.** Integration by parts relates the `j`-th moment of the
indefinite integral of a `C^∞` compactly-supported `h` to the `(j+1)`-th moment of `h`:
`(j+1) * ∫ y, y^j * (antideriv h) y = - ∫ y, y^(j+1) * h y`. -/
private lemma moment_antideriv {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hint : ∫ y, h y = 0) (j : ℕ) :
    ((j : ℝ) + 1) * ∫ y, y ^ j * antideriv h y = - ∫ y, y ^ (j + 1) * h y := by
  have hcont : Continuous h := hh.continuous
  have hAcont : Continuous (antideriv h) := (contDiff_antideriv hh hhc).continuous
  have hAsupp : HasCompactSupport (antideriv h) := hasCompactSupport_antideriv hhc hint
  have hAderiv : ∀ x, HasDerivAt (antideriv h) (h x) x := fun x =>
    hasDerivAt_antideriv hcont (integrableOn_Iic_of_compactSupport hcont hhc) x
  have hpoly : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ (j + 1)) (((j : ℝ) + 1) * x ^ j) x := by
    intro x; simpa using hasDerivAt_pow (j + 1) x
  -- Integrability of the three products appearing in integration by parts.
  have hi_uv' : Integrable (antideriv h * fun y => ((j : ℝ) + 1) * y ^ j) :=
    ((hAcont.mul (by fun_prop)).integrable_of_hasCompactSupport (hAsupp.mul_right))
  have hi_u'v : Integrable (h * fun y => y ^ (j + 1)) :=
    ((hcont.mul (by fun_prop)).integrable_of_hasCompactSupport (hhc.mul_right))
  have hi_uv : Integrable (antideriv h * fun y => y ^ (j + 1)) :=
    ((hAcont.mul (by fun_prop)).integrable_of_hasCompactSupport (hAsupp.mul_right))
  -- Integration by parts on (-∞, ∞).
  have key := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := antideriv h) (v := fun y => y ^ (j + 1)) (u' := h)
    (v' := fun y => ((j : ℝ) + 1) * y ^ j)
    (fun x _ => hAderiv x) (fun x _ => hpoly x) hi_uv' hi_u'v hi_uv
  rw [← MeasureTheory.integral_const_mul]
  simp only [show ∀ x : ℝ, ((j : ℝ) + 1) * (x ^ j * antideriv h x)
      = antideriv h x * (((j : ℝ) + 1) * x ^ j) from fun x => by ring,
    show ∀ x : ℝ, x ^ (j + 1) * h x = h x * x ^ (j + 1) from fun x => by ring]
  exact key

/-- If `g` is `C^∞`, compactly supported, `∫ g = 0`, and the `(j+1)`-st moments of `g` vanish
for `j ≤ d`, then the `j`-th moments of `antideriv g` vanish for `j ≤ d`. -/
private lemma moments_zero_antideriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hint : ∫ y, g y = 0) (d : ℕ)
    (hmom : ∀ j ≤ d + 1, ∫ y, y ^ j * g y = 0) :
    ∀ j ≤ d, ∫ y, y ^ j * antideriv g y = 0 := by
  intro j hj
  have hcoeff : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hkey := moment_antideriv hg hgc hint j
  have hzero : ∫ y, y ^ (j + 1) * g y = 0 := hmom (j + 1) (by omega)
  rw [hzero, neg_zero] at hkey
  exact (mul_eq_zero.1 hkey).resolve_left hcoeff

/-- If `g : ℝ → ℝ` is `C^∞`, compactly supported, and has vanishing moments
`∫ y, (y ^ j) * g y = 0` for all `j ≤ d`, then `g = iteratedDeriv (d+1) φ` for some `C^∞`
compactly-supported `φ`. (The `(d+1)`-fold indefinite integral `∫_{-∞}^x` stays compactly supported
exactly because the moments up to order `d` vanish.) -/
theorem exists_iteratedDeriv_eq_of_moments_zero {g : ℝ → ℝ} (d : ℕ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hmom : ∀ j ≤ d, ∫ y, (y ^ j) * g y = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ iteratedDeriv (d + 1) φ = g := by
  induction d generalizing g with
  | zero =>
    -- Single antiderivative: `∫ g = 0` makes it compactly supported, and its derivative is `g`.
    have hint : ∫ y, g y = 0 := by simpa using hmom 0 (le_refl 0)
    refine ⟨antideriv g, contDiff_antideriv hg hgc, hasCompactSupport_antideriv hgc hint, ?_⟩
    rw [iteratedDeriv_one]
    exact deriv_antideriv_eq hg.continuous hgc
  | succ d ih =>
    -- Step: `h := antideriv g` is `C^∞`, compactly supported, and its moments up to `d` vanish.
    have hint : ∫ y, g y = 0 := by simpa using hmom 0 (Nat.zero_le _)
    have hhsmooth : ContDiff ℝ ∞ (antideriv g) := contDiff_antideriv hg hgc
    have hhsupp : HasCompactSupport (antideriv g) := hasCompactSupport_antideriv hgc hint
    have hhmom : ∀ j ≤ d, ∫ y, y ^ j * antideriv g y = 0 :=
      moments_zero_antideriv hg hgc hint d hmom
    obtain ⟨ψ, hψsmooth, hψsupp, hψeq⟩ := ih (g := antideriv g) hhsmooth hhsupp hhmom
    refine ⟨ψ, hψsmooth, hψsupp, ?_⟩
    -- `iteratedDeriv (d+2) ψ = deriv (iteratedDeriv (d+1) ψ) = deriv (antideriv g) = g`.
    rw [iteratedDeriv_succ, hψeq]
    exact deriv_antideriv_eq hg.continuous hgc

end SmoothCompactAntideriv
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/


/-! # Distributional characterization of polynomials (degree ≤ d).
Intended Mathlib home: `Mathlib/Analysis/Distribution/…` (confirm with maintainers). -/

namespace PolynomialDistribution

open MeasureTheory

open scoped ContDiff

/-- Abstract factorization: if a functional `L` vanishes on `ker T`, it factors through `T`. -/
private lemma exists_factor {W : Type*} [AddCommGroup W] [Module ℝ W]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] W) (L : V →ₗ[ℝ] ℝ) (h : LinearMap.ker T ≤ LinearMap.ker L) :
    ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ v, L v = ℓ (T v) := by
  -- The functional `L` descends to the quotient `V ⧸ ker T`.
  set Lq : (V ⧸ LinearMap.ker T) →ₗ[ℝ] ℝ := (LinearMap.ker T).liftQ L h with hLq
  -- The map `T` descends to an injective map `Tq` from the quotient into `W`.
  set Tq : (V ⧸ LinearMap.ker T) →ₗ[ℝ] W := (LinearMap.ker T).liftQ T (le_refl _) with hTq
  have hTq_inj : Function.Injective Tq := by
    rw [← LinearMap.ker_eq_bot]
    exact (LinearMap.ker T).ker_liftQ_eq_bot' T rfl
  -- View `Tq` as an isomorphism onto its range, giving a functional on that submodule.
  let e : (V ⧸ LinearMap.ker T) ≃ₗ[ℝ] ↥(LinearMap.range Tq) :=
    LinearEquiv.ofInjective Tq hTq_inj
  let φ : ↥(LinearMap.range Tq) →ₗ[ℝ] ℝ :=
    Lq ∘ₗ (e.symm : ↥(LinearMap.range Tq) →ₗ[ℝ] _)
  -- Extend the functional along the submodule inclusion to all of `W`.
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend φ
  refine ⟨ℓ, fun v => ?_⟩
  have hmem : Tq ((LinearMap.ker T).mkQ v) ∈ LinearMap.range Tq := LinearMap.mem_range_self _ _
  have hev : e ((LinearMap.ker T).mkQ v) = ⟨Tq ((LinearMap.ker T).mkQ v), hmem⟩ := by
    apply Subtype.ext; simp [e, LinearEquiv.ofInjective_apply]
  have h1 : Lq ((LinearMap.ker T).mkQ v) = L v := (LinearMap.ker T).liftQ_apply L v
  have h2 : Tq ((LinearMap.ker T).mkQ v) = T v := (LinearMap.ker T).liftQ_apply T v
  have hφ : φ ⟨Tq ((LinearMap.ker T).mkQ v), hmem⟩ = L v := by
    simp only [φ, LinearMap.comp_apply, ← hev, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, h1]
  have hℓφ := DFunLike.congr_fun hℓ
    (⟨Tq ((LinearMap.ker T).mkQ v), hmem⟩ : ↥(LinearMap.range Tq))
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hℓφ
  rw [← h2, ← hφ, ← hℓφ]

/-- The `ℝ`-submodule of `C^∞` compactly-supported test functions `ℝ → ℝ`. -/
private def testSpace : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ HasCompactSupport g}
  add_mem' := fun hg hg' => ⟨hg.1.add hg'.1, hg.2.add hg'.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun c _ hg => ⟨hg.1.const_smul c, hg.2.smul_left⟩

/-- For a `C^∞` compactly-supported `g`, the monomial-weighted `y ^ k * g y` is integrable. -/
private lemma integrable_pow_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (k : ℕ) : Integrable (fun y => y ^ k * g y) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (continuous_pow k).mul hg.continuous
  · exact (hgc.mul_left (f := fun y : ℝ => y ^ k))

/-- Any linear functional on `Fin n → ℝ` is determined by its values on basis vectors:
`ℓ w = ∑ k, w k * ℓ (Pi.single k 1)`. -/
private lemma linFunctional_pi_eq_sum {n : ℕ} (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (w : Fin n → ℝ) : ℓ w = ∑ k, w k * ℓ (Pi.single k 1) := by
  rw [ℓ.pi_apply_eq_sum_univ w]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  congr 2 with j
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Integration of a test function against a polynomial expressed as weighted moment sum.
`∫ g · p.eval = ∑ k, c k * ∫ y^k * g y` when `p.eval y = ∑ k, c k * y^k`. -/
private lemma integral_mul_poly_eq_sum {d : ℕ} (c : Fin (d + 1) → ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hpeval : ∀ y : ℝ, (∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval y
      = ∑ k : Fin (d + 1), c k * y ^ (k : ℕ)) :
    ∫ y, g y * (∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval y
      = ∑ k : Fin (d + 1), c k * ∫ y, y ^ (k : ℕ) * g y := by
  calc ∫ y, g y * (∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval y
      = ∫ y, ∑ k : Fin (d + 1), c k * (y ^ (k : ℕ) * g y) := by
        congr 1; funext y; rw [hpeval]; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
    _ = ∑ k : Fin (d + 1), ∫ y, c k * (y ^ (k : ℕ) * g y) := by
        rw [MeasureTheory.integral_finsetSum]
        intro k _
        exact (integrable_pow_mul hg hgc k).const_mul (c k)
    _ = ∑ k : Fin (d + 1), c k * ∫ y, y ^ (k : ℕ) * g y := by
        apply Finset.sum_congr rfl; intro k _; rw [integral_const_mul]

/-- Distributional characterization of polynomials of degree `≤ d`: if a locally integrable
`f : ℝ → ℝ` annihilates (via `∫ g · f`) every `C^∞` compactly-supported test function `g` whose
moments `∫ yʲ · g y` vanish for all `j ≤ d`, then `f` agrees a.e. with a polynomial. The test
functions with vanishing moments are exactly those orthogonal to polynomials of degree `≤ d`, so
this says the annihilator of that space consists of the polynomials themselves. -/
theorem aePolynomial_of_annihilates_moment_vanishing {f : ℝ → ℝ} (d : ℕ)
    (hf : LocallyIntegrable f volume)
    (hann : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ j ≤ d, ∫ y, (y ^ j) * g y = 0) → ∫ y, g y * f y = 0) :
    ∃ p : Polynomial ℝ, f =ᵐ[volume] fun t => p.eval t := by
  -- The moment map `M` sending a test function to its first `d+1` moments.
  let M : testSpace →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
  { toFun := fun g k => ∫ y, y ^ (k : ℕ) * (g : ℝ → ℝ) y
    map_add' := fun g g' => by
      funext k
      simp only [Submodule.coe_add, Pi.add_apply]
      rw [← integral_add (integrable_pow_mul g.2.1 g.2.2 k) (integrable_pow_mul g'.2.1 g'.2.2 k)]
      congr 1; funext y; ring
    map_smul' := fun c g => by
      funext k
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
      rw [← integral_const_mul]
      congr 1; funext y; ring }
  -- The annihilation functional `L g = ∫ g · f`.
  let L : testSpace →ₗ[ℝ] ℝ :=
  { toFun := fun g => ∫ y, (g : ℝ → ℝ) y * f y
    map_add' := fun g g' => by
      simp only [Submodule.coe_add, Pi.add_apply]
      rw [← integral_add]
      · congr 1; funext y; ring
      · exact (hf.integrable_smul_left_of_hasCompactSupport g.2.1.continuous g.2.2)
      · exact (hf.integrable_smul_left_of_hasCompactSupport g'.2.1.continuous g'.2.2)
    map_smul' := fun c g => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← integral_const_mul]
      congr 1; funext y; ring }
  -- `ker M ⊆ ker L`, since vanishing moments imply annihilation by hypothesis.
  have hker : LinearMap.ker M ≤ LinearMap.ker L := by
    intro g hg
    simp only [LinearMap.mem_ker] at hg ⊢
    apply hann (g : ℝ → ℝ) g.2.1 g.2.2
    intro j hj
    have := congrFun hg ⟨j, by omega⟩
    exact this
  -- Factor `L` through `M`, obtaining the polynomial coefficients.
  obtain ⟨ℓ, hℓ⟩ := exists_factor M L hker
  set c : Fin (d + 1) → ℝ := fun k => ℓ (Pi.single k 1) with hc
  -- `ℓ` is determined by its values on basis vectors.
  have hℓsum : ∀ w : Fin (d + 1) → ℝ, ℓ w = ∑ k, w k * c k :=
    fun w => linFunctional_pi_eq_sum ℓ w
  -- Hence: for every test function, `∫ g·f = ∑ k, (∫ y^k g) · c k`.
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ y, g y * f y = ∑ k : Fin (d + 1), (∫ y, y ^ (k : ℕ) * g y) * c k := by
    intro g hg hgc
    have hmem : g ∈ testSpace := ⟨hg, hgc⟩
    have hLg : L ⟨g, hmem⟩ = ∫ y, g y * f y := rfl
    rw [← hLg, hℓ ⟨g, hmem⟩, hℓsum]
    rfl
  -- The candidate polynomial.
  set p : Polynomial ℝ :=
    ∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) with hp
  have hpeval : ∀ y : ℝ, p.eval y = ∑ k : Fin (d + 1), c k * y ^ (k : ℕ) := by
    intro y
    simp [hp, Polynomial.eval_finsetSum]
  refine ⟨p, ?_⟩
  have hf' : LocallyIntegrable (fun t => p.eval t) volume := (p.continuous).locallyIntegrable
  apply ae_eq_of_integral_contDiff_smul_eq hf hf'
  intro g hg hgc
  -- `ContDiff ℝ ∞` vs the `(↑⊤)` shape in the lemma statement.
  have hg' : ContDiff ℝ ∞ g := hg
  simp only [smul_eq_mul]
  -- RHS: `∫ g · p.eval = ∑ k, c k * ∫ y^k g` via `integral_mul_poly_eq_sum`.
  have hrhs : ∫ y, g y * p.eval y = ∑ k : Fin (d + 1), c k * ∫ y, y ^ (k : ℕ) * g y :=
    integral_mul_poly_eq_sum c hg' hgc hpeval
  rw [hrhs, key g hg' hgc]
  apply Finset.sum_congr rfl
  intro k _; rw [mul_comm]

end PolynomialDistribution
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/


/-! # Convolution of polynomials with test functions, and commutativity for the `mul` pairing.

Intended Mathlib home: `Mathlib/Analysis/Convolution` (confirm with maintainers). -/


namespace ConvolutionPolynomial

open MeasureTheory

/-- Commutativity of the real convolution taken against scalar multiplication `mul ℝ ℝ`. -/
theorem convolution_comm_mul (f g : ℝ → ℝ) :
    convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume
      = convolution g f (ContinuousLinearMap.mul ℝ ℝ) volume := by
  nth_rewrite 1 [← ContinuousLinearMap.flip_mul]
  rw [convolution_flip]

/-- `φ ⋆ σ` exists pointwise when `φ` is continuous with compact support and `σ` is locally
integrable. -/
theorem convolutionExists_left_mul {φ σ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hσ : LocallyIntegrable σ volume) :
    ConvolutionExists φ σ (ContinuousLinearMap.mul ℝ ℝ) volume :=
  hφc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hφ hσ

/-- `σ ⋆ ψ` exists pointwise when `ψ` is continuous with compact support and `σ` is locally
integrable. -/
theorem convolutionExists_right_mul {σ ψ : ℝ → ℝ} (hσ : LocallyIntegrable σ volume)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ConvolutionExists σ ψ (ContinuousLinearMap.mul ℝ ℝ) volume :=
  hψc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hσ hψ

-- ---------------------------------------------------------------------------
-- Private supporting lemmas
-- ---------------------------------------------------------------------------

/-- A continuous function times a continuous compactly-supported function is integrable. -/
private lemma integrable_mul_of_compactSupport {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun y => g y * ψ y) volume :=
  (hg.mul hψ).integrable_of_hasCompactSupport hψc.mul_left

/-- Pointwise expansion of `(x - y)^n * ψ y` as a finite sum via `sub_pow`. -/
private lemma monomial_conv_expand (n : ℕ) (x y : ℝ) (ψ : ℝ → ℝ) :
    (x - y) ^ n * ψ y =
      ∑ m ∈ Finset.range (n + 1),
        (x ^ m * ((-1 : ℝ) ^ (m + n) * y ^ (n - m) * (n.choose m : ℝ))) * ψ y := by
  rw [sub_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring

/-- Each summand `x^m * ((-1)^(m+n) * y^(n-m) * C(n,m)) * ψ y` is integrable in `y`. -/
private lemma monomial_conv_summand_integrable {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (n : ℕ) (x : ℝ) (m : ℕ) :
    Integrable
      (fun y => x ^ m * ((-1 : ℝ) ^ (m + n) * y ^ (n - m) * (n.choose m : ℝ)) * ψ y)
      volume := by
  have hrw : (fun y => x ^ m * ((-1 : ℝ) ^ (m + n) * y ^ (n - m) * (n.choose m : ℝ)) * ψ y)
      = fun y => (x ^ m * ((-1 : ℝ) ^ (m + n) * y ^ (n - m) * (n.choose m : ℝ))) * ψ y := by
    funext y; ring
  rw [hrw]
  exact integrable_mul_of_compactSupport hψ hψc _ (by fun_prop)

/-- The m-th coefficient `c m = ∫ y, ((-1)^(m+n) * y^(n-m) * C(n,m)) * ψ y`. -/
private noncomputable def monomialConvCoeff (ψ : ℝ → ℝ) (n : ℕ) : ℕ → ℝ :=
  fun m => ∫ y, ((-1 : ℝ) ^ (m + n) * y ^ (n - m) * (n.choose m : ℝ)) * ψ y

/-- Pulling the constant `x^m` out of the integral for coefficient `c m`. -/
private lemma monomial_conv_integral_eq (n : ℕ) (x : ℝ) (m : ℕ) (ψ : ℝ → ℝ) :
    ∫ y, x ^ m * ((-1 : ℝ) ^ (m + n) * y ^ (n - m) * (n.choose m : ℝ)) * ψ y
      = x ^ m * monomialConvCoeff ψ n m := by
  have hrw : (fun y => x ^ m * ((-1 : ℝ) ^ (m + n) * y ^ (n - m) * (n.choose m : ℝ)) * ψ y)
      = fun y => x ^ m * (((-1 : ℝ) ^ (m + n) * y ^ (n - m) * (n.choose m : ℝ)) * ψ y) := by
    funext y; ring
  rw [hrw, MeasureTheory.integral_const_mul]
  simp [monomialConvCoeff]

/-- The `n`-th coefficient of `monomialConvCoeff ψ n` equals `∫ ψ`. -/
private lemma monomialConvCoeff_top {ψ : ℝ → ℝ} (n : ℕ) :
    monomialConvCoeff ψ n n = ∫ y, ψ y := by
  simp only [monomialConvCoeff, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  have : (-1 : ℝ) ^ (n + n) = 1 := (Even.add_self n).neg_one_pow
  rw [this]; ring

/-- Each monomial in the assembled polynomial has degree `≤ n`. -/
private lemma monomial_conv_poly_deg_le (n m : ℕ) (c : ℕ → ℝ)
    (hm : m ∈ Finset.range (n + 1)) :
    (Polynomial.monomial m (c m)).natDegree ≤ n :=
  (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hm))

/-- For `poly_conv_isPoly`: each smul-monomial piece has degree `≤ p.natDegree`. -/
private lemma poly_conv_piece_deg_le {p : Polynomial ℝ} (qf : ℕ → Polynomial ℝ)
    (hqfd : ∀ k, (qf k).natDegree ≤ k) (k : ℕ)
    (hk : k ∈ Finset.range (p.natDegree + 1)) :
    (p.coeff k • qf k).natDegree ≤ p.natDegree :=
  (Polynomial.natDegree_smul_le _ _).trans
    ((hqfd k).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- For `poly_conv_isPoly`: summands for `k < p.natDegree` have zero coefficient at the top. -/
private lemma poly_conv_off_diag_coeff_zero {p : Polynomial ℝ} (qf : ℕ → Polynomial ℝ)
    (hqfd : ∀ k, (qf k).natDegree ≤ k) (k : ℕ)
    (hk : k ∈ Finset.range (p.natDegree + 1)) (hkn : k ≠ p.natDegree) :
    (p.coeff k • qf k).coeff p.natDegree = 0 := by
  rw [Polynomial.coeff_smul, smul_eq_mul]
  have hlt : (qf k).natDegree < p.natDegree :=
    lt_of_le_of_lt (hqfd k)
      (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkn)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

/-- Integrability of `p.coeff k * (x - y)^k * ψ y` in `y`. -/
private lemma poly_conv_summand_integrable {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (p : Polynomial ℝ) (x : ℝ) (k : ℕ) :
    Integrable (fun y => p.coeff k * (x - y) ^ k * ψ y) volume := by
  have hrw : (fun y => p.coeff k * (x - y) ^ k * ψ y)
      = fun y => (p.coeff k * (x - y) ^ k) * ψ y := by funext y; ring
  rw [hrw]
  exact integrable_mul_of_compactSupport hψ hψc _ (by fun_prop)

-- ---------------------------------------------------------------------------
-- Main theorems
-- ---------------------------------------------------------------------------

/-- Convolving the monomial `x ↦ xⁿ` with a continuous compactly-supported `ψ` gives a polynomial
of degree `≤ n` whose `n`-th coefficient is the `0`-th moment `∫ ψ`. -/
theorem monomial_conv_isPoly {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (n : ℕ) :
    ∃ q : Polynomial ℝ, (fun x : ℝ => ∫ y, (x - y) ^ n * ψ y) = (fun x => q.eval x)
      ∧ q.natDegree ≤ n ∧ q.coeff n = ∫ y, ψ y := by
  set c := monomialConvCoeff ψ n with hc_def
  refine ⟨∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (c m), ?_, ?_, ?_⟩
  · -- the convolution equals the polynomial's evaluation
    funext x
    have hsum : (fun y => (x - y) ^ n * ψ y)
        = fun y => ∑ m ∈ Finset.range (n + 1),
            (x ^ m * ((-1 : ℝ) ^ (m + n) * y ^ (n - m) * (n.choose m : ℝ))) * ψ y :=
      funext (fun y => monomial_conv_expand n x y ψ)
    rw [hsum, MeasureTheory.integral_finsetSum]
    · simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [monomial_conv_integral_eq n x m ψ, mul_comm (x ^ m) (c m)]
    · intro m _
      exact monomial_conv_summand_integrable hψ hψc n x m
  · -- degree bound: each monomial has degree ≤ n
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun m hm => monomial_conv_poly_deg_le n m c hm)
  · -- the n-th coefficient picks out the m = n term
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial, if_pos rfl]
      exact monomialConvCoeff_top n
    · intro m hm hmn
      rw [Polynomial.coeff_monomial, if_neg hmn]
    · intro hn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Convolving a polynomial `p` (as a function) with a continuous compactly-supported `ψ` gives a
polynomial of `natDegree ≤ p.natDegree`, whose `p.natDegree`-th coefficient is
`p.leadingCoeff * ∫ ψ`. -/
theorem poly_conv_isPoly {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, (fun x : ℝ => ∫ y, p.eval (x - y) * ψ y) = (fun x => q.eval x)
      ∧ q.natDegree ≤ p.natDegree ∧ q.coeff p.natDegree = p.leadingCoeff * ∫ y, ψ y := by
  -- for each `k`, monomial_conv_isPoly gives `q_k` representing `∫ (x-y)^k ψ`
  choose qf hqf hqfd hqfc using fun k : ℕ => monomial_conv_isPoly hψ hψc k
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • qf k, ?_, ?_, ?_⟩
  · -- the convolution equals the evaluation of `q`
    funext x
    have hsum : (fun y => p.eval (x - y) * ψ y)
        = fun y => ∑ k ∈ Finset.range (p.natDegree + 1),
            (p.coeff k * (x - y) ^ k) * ψ y := by
      funext y
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    rw [hsum, MeasureTheory.integral_finsetSum]
    · simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hre : (fun y => p.coeff k * (x - y) ^ k * ψ y)
          = fun y => p.coeff k * ((x - y) ^ k * ψ y) := by funext y; ring
      rw [hre, MeasureTheory.integral_const_mul, congrFun (hqf k) x]
    · intro k _
      exact poly_conv_summand_integrable hψ hψc p x k
  · -- degree bound
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun k hk => poly_conv_piece_deg_le qf hqfd k hk)
  · -- top coefficient: only k = p.natDegree contributes
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single p.natDegree]
    · rw [Polynomial.coeff_smul, smul_eq_mul, hqfc, Polynomial.coeff_natDegree]
    · intro k hk hkn
      exact poly_conv_off_diag_coeff_zero qf hqfd k hk hkn
    · intro hn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p.natDegree)) hn

/-- When `∫ ψ ≠ 0`, the convolution of a polynomial `p` with `ψ` preserves the degree exactly. -/
theorem natDegree_poly_conv_eq {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (p : Polynomial ℝ) (hmom : (∫ y, ψ y) ≠ 0) :
    ∃ q : Polynomial ℝ, (fun x : ℝ => ∫ y, p.eval (x - y) * ψ y) = (fun x => q.eval x)
      ∧ q.natDegree = p.natDegree := by
  rcases eq_or_ne p 0 with hp | hp
  · -- `p = 0`: the convolution is the zero function, represented by the zero polynomial
    refine ⟨0, ?_, by simp [hp]⟩
    subst hp
    funext x
    simp
  · -- `p ≠ 0`: reuse `poly_conv_isPoly`; the top coefficient is nonzero, forcing equality
    obtain ⟨q, hq, hqle, hqc⟩ := poly_conv_isPoly hψ hψc p
    refine ⟨q, hq, le_antisymm hqle ?_⟩
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hqc]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) hmom

end ConvolutionPolynomial
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/


/-! # Uniform iterated-derivative bound for polynomial convolutions.

If convolving a fixed locally integrable `σ` against every smooth compactly-supported test function
yields an everywhere polynomial, then a single `d` bounds all those polynomials' degrees
simultaneously (equivalently, the `(d+1)`-st iterated derivative of each such convolution vanishes).

The argument is elementary and Baire-free: convolving against a fixed normalized bump `ψ₀`
(`∫ ψ₀ = 1`) preserves polynomial degree, and associativity/commutativity of convolution relates
`φ ⋆ σ` to `ψ₀ ⋆ σ`. Intended Mathlib home: alongside `Mathlib/Analysis/Convolution`. -/

namespace ConvolutionDegreeBound

open MeasureTheory

open scoped ContDiff

-- ---------------------------------------------------------------------------
-- Private helpers for conv_left_comm_mul
-- ---------------------------------------------------------------------------

/-- `ContinuousLinearMap.mul ℝ ℝ` satisfies the associativity coherence condition for
`convolution_assoc`. -/
private lemma mul_bilin_assoc : ∀ (x y z : ℝ),
    ((ContinuousLinearMap.mul ℝ ℝ) ((ContinuousLinearMap.mul ℝ ℝ) x y)) z
      = (ContinuousLinearMap.mul ℝ ℝ) x ((ContinuousLinearMap.mul ℝ ℝ) y z) := by
  intro x y z; simp [mul_assoc]

/-- Local integrability of `‖σ‖` follows from local integrability of `σ`. -/
private lemma locallyIntegrable_norm {σ : ℝ → ℝ} (hσ : LocallyIntegrable σ volume) :
    LocallyIntegrable (fun y => ‖σ y‖) volume := by
  intro x; obtain ⟨s, hs, hint⟩ := hσ x; exact ⟨s, hs, hint.norm⟩

/-- Continuity of `‖σ‖ ⋆ ‖ψ‖` when `σ` is locally integrable, `ψ` continuous with compact
support. -/
private lemma norm_conv_continuous {σ ψ : ℝ → ℝ} (hσ : LocallyIntegrable σ volume)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Continuous (convolution (fun y => ‖σ y‖) (fun y => ‖ψ y‖)
      (ContinuousLinearMap.mul ℝ ℝ) volume) :=
  hψc.norm.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_norm hσ) hψ.norm

/-- LHS associativity step: `(φ ⋆ σ) ⋆ ψ = φ ⋆ (σ ⋆ ψ)` pointwise. -/
private lemma conv_assoc_lhs {σ φ ψ : ℝ → ℝ} (hσ : LocallyIntegrable σ volume)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (x : ℝ) :
    convolution (convolution φ σ (ContinuousLinearMap.mul ℝ ℝ) volume) ψ
        (ContinuousLinearMap.mul ℝ ℝ) volume x
      = convolution φ (convolution σ ψ (ContinuousLinearMap.mul ℝ ℝ) volume)
        (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  refine convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) mul_bilin_assoc
    hφ.aestronglyMeasurable hσ.aestronglyMeasurable hψ.aestronglyMeasurable ?_ ?_ ?_
  · exact Filter.Eventually.of_forall
      (fun y => ConvolutionPolynomial.convolutionExists_left_mul hφ hφc hσ y)
  · exact Filter.Eventually.of_forall
      (fun y => ConvolutionPolynomial.convolutionExists_right_mul
        (locallyIntegrable_norm hσ) hψ.norm hψc.norm y)
  · exact ConvolutionPolynomial.convolutionExists_left_mul hφ.norm hφc.norm
      (norm_conv_continuous hσ hψ hψc).locallyIntegrable x

/-- RHS associativity step: `(φ ⋆ ψ) ⋆ σ = φ ⋆ (ψ ⋆ σ)` pointwise. -/
private lemma conv_assoc_rhs {σ φ ψ : ℝ → ℝ} (hσ : LocallyIntegrable σ volume)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (x : ℝ) :
    convolution (convolution φ ψ (ContinuousLinearMap.mul ℝ ℝ) volume) σ
        (ContinuousLinearMap.mul ℝ ℝ) volume x
      = convolution φ (convolution ψ σ (ContinuousLinearMap.mul ℝ ℝ) volume)
        (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  refine convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) mul_bilin_assoc
    hφ.aestronglyMeasurable hψ.aestronglyMeasurable hσ.aestronglyMeasurable ?_ ?_ ?_
  · exact Filter.Eventually.of_forall
      (fun y => ConvolutionPolynomial.convolutionExists_left_mul hφ hφc hψ.locallyIntegrable y)
  · exact Filter.Eventually.of_forall
      (fun y => ConvolutionPolynomial.convolutionExists_left_mul hψ.norm hψc.norm
        (locallyIntegrable_norm hσ) y)
  · have hcom :
        convolution (fun y => ‖ψ y‖) (fun y => ‖σ y‖) (ContinuousLinearMap.mul ℝ ℝ) volume
          = convolution (fun y => ‖σ y‖) (fun y => ‖ψ y‖) (ContinuousLinearMap.mul ℝ ℝ) volume :=
      ConvolutionPolynomial.convolution_comm_mul _ _
    rw [hcom]
    exact ConvolutionPolynomial.convolutionExists_left_mul hφ.norm hφc.norm
      (norm_conv_continuous hσ hψ hψc).locallyIntegrable x

-- ---------------------------------------------------------------------------
-- Public theorem (1 of 2) — needed by the helpers below
-- ---------------------------------------------------------------------------

/-- `(φ ⋆ σ) ⋆ ψ = (φ ⋆ ψ) ⋆ σ` for the real (`mul`) convolution, with `σ` locally integrable
and `φ, ψ` continuous with compact support. -/
theorem conv_left_comm_mul {σ φ ψ : ℝ → ℝ} (hσ : LocallyIntegrable σ volume)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    convolution (convolution φ σ (ContinuousLinearMap.mul ℝ ℝ) volume) ψ
        (ContinuousLinearMap.mul ℝ ℝ) volume
      = convolution (convolution φ ψ (ContinuousLinearMap.mul ℝ ℝ) volume) σ
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  -- LHS: `(φ ⋆ σ) ⋆ ψ = φ ⋆ (σ ⋆ ψ)`
  have hLHS := conv_assoc_lhs hσ hφ hφc hψ hψc x
  -- RHS: `(φ ⋆ ψ) ⋆ σ = φ ⋆ (ψ ⋆ σ)`
  have hRHS := conv_assoc_rhs hσ hφ hφc hψ hψc x
  rw [hLHS, hRHS]
  -- inner factors agree by commutativity: `σ ⋆ ψ = ψ ⋆ σ`
  congr 1
  exact ConvolutionPolynomial.convolution_comm_mul σ ψ

-- ---------------------------------------------------------------------------
-- Private helpers for exists_uniform_degree_bound
-- ---------------------------------------------------------------------------

/-- Orientation bridge: `(p.eval) ⋆ ψ` as a convolution equals the explicit integral form
used by `natDegree_poly_conv_eq`. -/
private lemma poly_conv_bridge (p : Polynomial ℝ) (ψ : ℝ → ℝ) :
    convolution (fun x => p.eval x) ψ (ContinuousLinearMap.mul ℝ ℝ) volume
      = fun x => ∫ y, p.eval (x - y) * ψ y := by
  rw [ConvolutionPolynomial.convolution_comm_mul]
  funext x
  rw [convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp [mul_comm]

/-- Route A: `(φ ⋆ ψ₀) ⋆ σ = q1.eval` via rewriting through `(φ ⋆ σ) ⋆ ψ₀ = pφ ⋆ ψ₀`. -/
private lemma route_A_eq {σ φ ψ₀ : ℝ → ℝ} (hσ : LocallyIntegrable σ volume)
    (hφcont : Continuous φ) (hφc : HasCompactSupport φ)
    (hψ₀cont : Continuous ψ₀) (hψ₀c : HasCompactSupport ψ₀)
    {pφ : Polynomial ℝ}
    (hpφ : convolution φ σ (ContinuousLinearMap.mul ℝ ℝ) volume = fun t => pφ.eval t)
    {q1 : Polynomial ℝ}
    (hq1 : (fun x => ∫ y, pφ.eval (x - y) * ψ₀ y) = fun x => q1.eval x) :
    convolution (convolution φ ψ₀ (ContinuousLinearMap.mul ℝ ℝ) volume) σ
        (ContinuousLinearMap.mul ℝ ℝ) volume
      = fun x => q1.eval x := by
  rw [← conv_left_comm_mul hσ hφcont hφc hψ₀cont hψ₀c, hpφ, poly_conv_bridge, hq1]

/-- Route B: `(φ ⋆ ψ₀) ⋆ σ = q2.eval` via rewriting through `(ψ₀ ⋆ φ) ⋆ σ = p₀ ⋆ φ`. -/
private lemma route_B_eq {σ φ ψ₀ : ℝ → ℝ} (hσ : LocallyIntegrable σ volume)
    (hφcont : Continuous φ) (hφc : HasCompactSupport φ)
    (hψ₀cont : Continuous ψ₀) (hψ₀c : HasCompactSupport ψ₀)
    {p₀ : Polynomial ℝ}
    (hp₀ : convolution ψ₀ σ (ContinuousLinearMap.mul ℝ ℝ) volume = fun t => p₀.eval t)
    {q2 : Polynomial ℝ}
    (hq2 : (fun x => ∫ y, p₀.eval (x - y) * φ y) = fun x => q2.eval x) :
    convolution (convolution φ ψ₀ (ContinuousLinearMap.mul ℝ ℝ) volume) σ
        (ContinuousLinearMap.mul ℝ ℝ) volume
      = fun x => q2.eval x := by
  rw [ConvolutionPolynomial.convolution_comm_mul φ ψ₀,
    ← conv_left_comm_mul hσ hψ₀cont hψ₀c hφcont hφc, hp₀, poly_conv_bridge, hq2]

-- ---------------------------------------------------------------------------
-- Public theorem (2 of 2)
-- ---------------------------------------------------------------------------

/-- **Uniform degree bound.** If convolving a fixed locally integrable `σ` against every `C^∞`
compactly-supported kernel `φ` is an everywhere polynomial, then there is a single `d : ℕ` bounding
the degree of *all* of them simultaneously, expressed as the vanishing of the `(d+1)`-st iterated
derivative.

The proof is elementary and Baire-free. Fix a normalized smooth bump `ψ₀` with `∫ ψ₀ = 1`; by
hypothesis `ψ₀ ⋆ σ` is a polynomial `p₀`, and we show `d := p₀.natDegree` works. For any test `φ`,
with `φ ⋆ σ = pφ`, compute `(φ ⋆ ψ₀) ⋆ σ` two ways via convolution associativity/commutativity
(`conv_left_comm_mul`): one route gives `pφ ⋆ ψ₀`, which has `natDegree = pφ.natDegree` since
convolving against `ψ₀` preserves degree (`∫ ψ₀ = 1 ≠ 0`, `natDegree_poly_conv_eq`); the other
gives `p₀ ⋆ φ`, which has `natDegree ≤ p₀.natDegree` (`poly_conv_isPoly`). Both represent the same
function, so `pφ.natDegree ≤ p₀.natDegree` (`Polynomial.funext`), and the bound follows from
`iteratedDeriv_succ_eq_zero_of_natDegree_le`. -/
theorem exists_uniform_degree_bound {σ : ℝ → ℝ} (hσ : LocallyIntegrable σ volume)
    (H : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ p : Polynomial ℝ,
        convolution φ σ (ContinuousLinearMap.mul ℝ ℝ) volume = fun t => p.eval t) :
    ∃ d : ℕ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      iteratedDeriv (d + 1) (convolution φ σ (ContinuousLinearMap.mul ℝ ℝ) volume) = 0 := by
  -- a fixed smooth compactly-supported bump with `∫ ψ₀ = 1`
  let b0 : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  set ψ₀ : ℝ → ℝ := b0.normed volume with hψ₀def
  have hψ₀sm : ContDiff ℝ ∞ ψ₀ := b0.contDiff_normed
  have hψ₀cont : Continuous ψ₀ := hψ₀sm.continuous
  have hψ₀c : HasCompactSupport ψ₀ := b0.hasCompactSupport_normed
  have hψ₀int : (∫ y, ψ₀ y) = 1 := b0.integral_normed
  have hψ₀mom : (∫ y, ψ₀ y) ≠ 0 := by rw [hψ₀int]; exact one_ne_zero
  -- degree of `ψ₀ ⋆ σ` gives the uniform bound `d₀`
  obtain ⟨p₀, hp₀⟩ := H ψ₀ hψ₀sm hψ₀c
  refine ⟨p₀.natDegree, fun φ hφ hφc => ?_⟩
  have hφcont : Continuous φ := hφ.continuous
  obtain ⟨pφ, hpφ⟩ := H φ hφ hφc
  -- it suffices to bound `pφ.natDegree` by `p₀.natDegree`
  suffices hbound : pφ.natDegree ≤ p₀.natDegree by
    rw [hpφ]
    exact IteratedDerivPolynomial.iteratedDeriv_succ_eq_zero_of_natDegree_le hbound
  -- Route A: via `(φ ⋆ σ) ⋆ ψ₀ = pφ ⋆ ψ₀`, degree `= pφ.natDegree`
  obtain ⟨q1, hq1, hq1deg⟩ := ConvolutionPolynomial.natDegree_poly_conv_eq hψ₀cont hψ₀c pφ hψ₀mom
  -- Route B: via `(ψ₀ ⋆ σ) ⋆ φ = p₀ ⋆ φ`, degree `≤ p₀.natDegree`
  obtain ⟨q2, hq2, hq2deg, -⟩ := ConvolutionPolynomial.poly_conv_isPoly hφcont hφc p₀
  -- the two polynomial representations of `F` agree, so `q1 = q2`
  have hFA := route_A_eq hσ hφcont hφc hψ₀cont hψ₀c hpφ hq1
  have hFB := route_B_eq hσ hφcont hφc hψ₀cont hψ₀c hp₀ hq2
  have hq12 : q1 = q2 :=
    Polynomial.funext (fun r => congrFun (hFA.symm.trans hFB) r)
  rw [← hq1deg, hq12]
  exact hq2deg

end ConvolutionDegreeBound
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/

/-! # Mollification: smoothness (E), the nonpolynomial mollifier (D), and the M-class membrane (A).

This file builds the mollification (convolution) layer of the top-down Leshno (1993) universal
approximation scaffold:

* `mollify σ φ` — the convolution `x ↦ ∫ σ (x - y) · φ y`, smoothing an `M`-class activation `σ`
  against a smooth compactly-supported kernel `φ`;
* `contDiff_mollify` (E) — the mollification of an `M`-class `σ` by a smooth compactly-supported
  kernel is `C^∞`;
* `exists_nonpoly_mollify` (D, proved) — a non-a.e.-polynomial `M`-class `σ` admits a kernel whose
  mollification is not an everywhere polynomial;
* `mollify_ridge_mem_T` (A, proved — the hard M-class core) — every dilated/translated ridge of a
  mollified `M`-class `σ` lands in the continuous-core submodule `T`.
-/

namespace UniversalApproximation.Leshno

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An `M`-class `σ` is a.e.-strongly-measurable: `σ` is continuous on the open set
`G := (closure {t | ¬ ContinuousAt σ t})ᶜ` whose complement is null (`ClassM.discNull`), so it is
a.e.-strongly-measurable on `volume.restrict G = volume`. -/
theorem ClassM.aestronglyMeasurable {σ : ℝ → ℝ} (hσ : ClassM σ) :
    AEStronglyMeasurable σ volume := by
  set G : Set ℝ := (closure {t | ¬ ContinuousAt σ t})ᶜ with hG
  have hGopen : IsOpen G := isClosed_closure.isOpen_compl
  have hcont : ContinuousOn σ G := by
    intro x hx
    have hx' : ContinuousAt σ x := by
      by_contra h
      exact hx (subset_closure h)
    exact hx'.continuousWithinAt
  have hmeas : AEStronglyMeasurable σ (volume.restrict G) :=
    hcont.aestronglyMeasurable hGopen.measurableSet
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ G := by
    rw [ae_iff]
    simpa [hG, compl_compl] using hσ.discNull
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hmeas

/-- An `M`-class `σ` is locally integrable: on each closed interval `Icc (x-1) (x+1)` (a
neighbourhood of `x`) the local bound `ClassM.locBdd` gives `|σ| ≤ C`, and bounded +
a.e.-strongly-measurable on a finite-measure set is integrable (`Measure.integrableOn_of_bounded`).
-/
theorem ClassM.locallyIntegrable {σ : ℝ → ℝ} (hσ : ClassM σ) :
    LocallyIntegrable σ volume := by
  intro x
  obtain ⟨C, hC⟩ := hσ.locBdd (|x| + 1)
  refine ⟨Set.Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  apply Measure.integrableOn_of_bounded (M := C)
  · exact (measure_Icc_lt_top).ne
  · exact hσ.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro t ht
    have htR : |t| ≤ |x| + 1 := by
      rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, neg_abs_le x, le_abs_self x]
    simpa [Real.norm_eq_abs] using hC t htR

/-- E. The mollification of an `M`-class `σ` by a smooth compactly-supported kernel is `C^∞`.

Proof: `mollify σ φ` is the Mathlib convolution `φ ⋆[ContinuousLinearMap.mul ℝ ℝ] σ` (since
`(φ ⋆[mul] σ) x = ∫ t, φ t * σ (x - t)` by `convolution_mul`, and the integrands agree by
`mul_comm`). Then `HasCompactSupport.contDiff_convolution_left` yields `C^∞` from
`HasCompactSupport φ`, `ContDiff ℝ ∞ φ` and `LocallyIntegrable σ volume`; the latter comes from
`ClassM.locallyIntegrable` (local boundedness + a.e. continuity). -/
theorem contDiff_mollify {σ φ : ℝ → ℝ} (hσ : ClassM σ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : ContDiff ℝ ∞ (mollify σ φ) := by
  rw [mollify_eq_convolution]
  exact hφc.contDiff_convolution_left _ hφ hσ.locallyIntegrable

/-- The reflection `g' y = g (-y)` of a test function keeps its moments vanishing up to `d`: for
`j ≤ d`, `∫ y, y ^ j * g (-y) = (-1) ^ j * ∫ y, y ^ j * g y = 0`, using neg-invariance of Lebesgue
measure (`integral_neg_eq_self`) to fold the reflection back into the moment integral. -/
private theorem reflect_moments_zero {g : ℝ → ℝ} {d : ℕ}
    (hmom : ∀ j ≤ d, ∫ y, y ^ j * g y = 0) :
    ∀ j ≤ d, ∫ y, y ^ j * g (-y) = 0 := by
  intro j hj
  have hflip : ∫ y, y ^ j * g (-y) = ∫ y, (-1 : ℝ) ^ j * (y ^ j * g y) := by
    rw [← integral_neg_eq_self (fun y => (-1 : ℝ) ^ j * (y ^ j * g y)) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change y ^ j * g (-y) = (-1) ^ j * ((-y) ^ j * g (-y))
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hflip, integral_const_mul, hmom j hj, mul_zero]

/-- Non-polynomial-preservation step for `exists_nonpoly_mollify`. Under the uniform degree bound
`iteratedDeriv (d+1) (mollify σ φ) = 0` for every smooth compact `φ`, the `M`-class `σ` annihilates
every moment-vanishing test function `g`: `∫ y, g y * σ y = 0`.

Argument: reflect `g` to `g' y = g (-y)` (smooth, compactly supported, moments still vanish up to
`d` by `reflect_moments_zero`); write `g' = iteratedDeriv (d+1) ψ` for a smooth compact `ψ`
(`SmoothCompactAntideriv.exists_iteratedDeriv_eq_of_moments_zero`); differentiate through the
convolution (`ConvolutionIteratedDeriv.iteratedDeriv_convolution_left` via `mollify_eq_convolution`)
to get `mollify σ g' = iteratedDeriv (d+1) (mollify σ ψ) = 0`; finally the point value
`mollify σ g' 0 = ∫ y, σ (-y) * g (-y) = ∫ y, σ y * g y` (neg-invariance) gives the annihilation. -/
private theorem mollify_annihilates_of_iteratedDeriv_zero {σ : ℝ → ℝ}
    (hσ : LocallyIntegrable σ volume) {d : ℕ}
    (hd : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      iteratedDeriv (d + 1) (mollify σ φ) = 0)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hmom : ∀ j ≤ d, ∫ y, y ^ j * g y = 0) :
    ∫ y, g y * σ y = 0 := by
  -- Reflection `g̃ y = g (-y)`: smooth, compactly supported, moments still vanish up to `d`.
  set g' : ℝ → ℝ := fun y => g (-y) with hg'def
  have hg'smooth : ContDiff ℝ ∞ g' := hg.comp contDiff_neg
  have hg'supp : HasCompactSupport g' :=
    hgc.comp_homeomorph (Homeomorph.neg ℝ)
  have hg'mom : ∀ j ≤ d, ∫ y, y ^ j * g' y = 0 := reflect_moments_zero hmom
  -- Write `g̃ = iteratedDeriv (d+1) ψ` for a smooth compact `ψ`.
  obtain ⟨ψ, hψ, hψc, hψeq⟩ :=
    SmoothCompactAntideriv.exists_iteratedDeriv_eq_of_moments_zero d hg'smooth hg'supp hg'mom
  -- `mollify σ g̃ = iteratedDeriv (d+1) (mollify σ ψ) = 0`.
  have hmoll : mollify σ g' = 0 := by
    have h1 : iteratedDeriv (d + 1) (mollify σ ψ) = mollify σ g' := by
      rw [mollify_eq_convolution σ ψ,
        ConvolutionIteratedDeriv.iteratedDeriv_convolution_left (d + 1) hψ hψc hσ,
        hψeq, ← mollify_eq_convolution σ g']
    rw [← h1, hd ψ hψ hψc]
  -- The point value at `0` is the annihilation integral, after a neg substitution.
  have hpt : mollify σ g' 0 = 0 := by rw [hmoll]; rfl
  have hexpand : mollify σ g' 0 = ∫ y, σ y * g y := by
    have : mollify σ g' 0 = ∫ y, σ (-y) * g (-y) := by
      simp only [mollify, zero_sub, hg'def]
    rw [this]
    exact integral_neg_eq_self (fun y => σ y * g y) volume
  rw [← hpt, hexpand]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  ring

/-- D (proved). A non-a.e.-polynomial `M`-class `σ` admits a smooth compactly-supported kernel whose
mollification is not an everywhere polynomial.

This is now fully proved (`sorryAx`-free) from proved Contrib leaves, including the uniform degree
bound `ConvolutionDegreeBound.exists_uniform_degree_bound` (itself proved via convolution
degree-invariance, no Baire). Argument (contrapositive): assume every mollification `mollify σ φ` is
an everywhere polynomial. The degree bound gives a `d` with `iteratedDeriv (d+1) (mollify σ φ) = 0`
for all `φ`. For any test `g` with vanishing moments up to `d`, its reflection `g̃ y = g (-y)` also
has vanishing moments up to `d`, so `g̃ = iteratedDeriv (d+1) ψ` for a smooth compact `ψ`
(`SmoothCompactAntideriv.exists_iteratedDeriv_eq_of_moments_zero`). Differentiation through the
convolution (`ConvolutionIteratedDeriv.iteratedDeriv_convolution_left`, via
`mollify_eq_convolution`) gives `mollify σ g̃ = iteratedDeriv (d+1) (mollify σ ψ) = 0`, whence the
point value `mollify σ g̃ 0 = ∫ y, σ (-y) * g (-y) = ∫ y, σ y * g y = 0` (Lebesgue is
neg-invariant). Thus `σ` annihilates every moment-vanishing test function, so by
`PolynomialDistribution.aePolynomial_of_annihilates_moment_vanishing` it is a.e. a polynomial —
contradicting `hnp`. -/
theorem exists_nonpoly_mollify {σ : ℝ → ℝ} (hσ : ClassM σ) (hnp : ¬ IsAEPolynomial σ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ¬ IsPolynomialFun (mollify σ φ) := by
  by_contra hcon
  -- Contrapositive: every mollification is an everywhere polynomial.
  push Not at hcon
  have H' : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → IsPolynomialFun (mollify σ φ) :=
    hcon
  apply hnp
  -- Uniform degree bound (proved via convolution degree-invariance).
  -- General (convolution-form) hypothesis from the mollify-form `H'`.
  have Hconv : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ p : Polynomial ℝ,
        convolution φ σ (ContinuousLinearMap.mul ℝ ℝ) volume = fun t => p.eval t := by
    intro φ hφ hφc
    obtain ⟨p, hp⟩ := H' φ hφ hφc          -- hp : mollify σ φ = fun t => p.eval t
    exact ⟨p, by rw [← mollify_eq_convolution]; exact hp⟩
  obtain ⟨d, hdC⟩ :=
    ConvolutionDegreeBound.exists_uniform_degree_bound hσ.locallyIntegrable Hconv
  -- Back to mollify form for the rest of the proof.
  have hd : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      iteratedDeriv (d + 1) (mollify σ φ) = 0 := by
    intro φ hφ hφc
    rw [mollify_eq_convolution]; exact hdC φ hφ hφc
  -- `σ` annihilates every moment-vanishing test function ⇒ `σ` is a.e. a polynomial.
  apply PolynomialDistribution.aePolynomial_of_annihilates_moment_vanishing d
    hσ.locallyIntegrable
  intro g hg hgc hmom
  exact mollify_annihilates_of_iteratedDeriv_zero hσ.locallyIntegrable hd hg hgc hmom

/-- Assembly core (σ-regularity-independent): if the ridge `x ↦ (σ⋆φ)(lam*(⟪w,x⟫+b)+c)` is a
uniform-on-`K` limit of the point-sampling Riemann sums (each of which is a `genSpan` element via
`genFun_reparam_mem`), it lies in `T σ K`. -/
private theorem mollify_ridge_mem_T_of_uniformRiemann {σ φ : ℝ → ℝ} (M : ℝ)
    (K : Set E) (w : E) (b lam c : ℝ)
    (hcont : Continuous fun x : ↥K => mollify σ φ (lam * (⟪w, (x : E)⟫ + b) + c))
    (hunif : TendstoUniformlyOn
      (fun m (x : ↥K) => UniformRiemannConvolution.riemannSum σ φ M m (lam * (⟪w, (x:E)⟫ + b) + c))
      (fun x : ↥K => mollify σ φ (lam * (⟪w, (x : E)⟫ + b) + c)) Filter.atTop Set.univ) :
    (⟨fun x : ↥K => mollify σ φ (lam * (⟪w, (x : E)⟫ + b) + c), hcont⟩ : C(↥K, ℝ)) ∈ T σ K := by
  intro ε hε
  -- Extract a partition index `m` for which the Riemann sum is uniformly within `ε`.
  obtain ⟨m, hm⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).exists
  -- The Riemann sum, as a function of `x`, lies in `genSpan σ K`.
  refine ⟨fun x : ↥K => UniformRiemannConvolution.riemannSum σ φ M m
      (lam * (⟪w, (x : E)⟫ + b) + c), ?_, ?_⟩
  · -- It is a finite ℝ-combination of reparametrised generators.
    rw [show (fun x : ↥K => UniformRiemannConvolution.riemannSum σ φ M m
        (lam * (⟪w, (x : E)⟫ + b) + c))
        = ∑ i ∈ Finset.range m,
            (φ (-M + (i : ℝ) * (2 * M / m)) * (2 * M / m)) •
              (fun x : ↥K =>
                σ (lam * (⟪w, (x : E)⟫ + b) + (c - (-M + (i : ℝ) * (2 * M / m))))) from ?_]
    · refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
      exact genFun_reparam_mem σ K lam w b (c - (-M + (i : ℝ) * (2 * M / m)))
    · funext x
      simp only [UniformRiemannConvolution.riemannSum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hsub : lam * (⟪w, (x : E)⟫ + b) + c - (-M + (i : ℝ) * (2 * M / m))
          = lam * (⟪w, (x : E)⟫ + b) + (c - (-M + (i : ℝ) * (2 * M / m))) := by ring
      rw [hsub]; ring
  · intro x
    have := hm x (Set.mem_univ x)
    rwa [Real.dist_eq] at this

/-- A (proved — hard M-class core). For `M`-class `σ`, every dilated/translated ridge of the smooth
mollification `σ ⋆ φ` lies in the continuous-core submodule `T`: it is an everywhere-sup limit on
`K` of `genSpan` elements (the Riemann sums of the convolution integral).

Proof. Feeds the a.e.-continuous M-class Riemann core
`UniformRiemannConvolution.tendstoUniformly_riemannSum_aeContinuous` (using `hσ.locBdd` and
`hσ.discNull`). Choose `M > 0` with `support φ ⊆ Icc (-M) M`; the
ridge parametrisation `p : ↥K → ℝ` has compact range (`hK`); uniform Riemann convergence on
`range p` transports to uniform-on-`univ` of `↥K`, and `mollify_ridge_mem_T_of_uniformRiemann` packs
each Riemann sum as a `genSpan σ K` element via `genFun_reparam_mem`, giving membership in `T σ K`.
-/
theorem mollify_ridge_mem_T {σ φ : ℝ → ℝ} (hσ : ClassM σ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (K : Set E) (hK : IsCompact K) (w : E) (b lam c : ℝ)
    (hcont : Continuous fun x : ↥K => mollify σ φ (lam * (⟪w, (x : E)⟫ + b) + c)) :
    (⟨fun x : ↥K => mollify σ φ (lam * (⟪w, (x : E)⟫ + b) + c), hcont⟩
      : C(↥K, ℝ)) ∈ T σ K := by
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  -- Choose `M > 0` with `support φ ⊆ Icc (-M) M` from compact support of `φ`.
  have hbdd_supp : Bornology.IsBounded (Function.support φ) :=
    (hφc.isCompact).isBounded.subset (subset_closure)
  obtain ⟨M, hM, hsubball⟩ := hbdd_supp.subset_closedBall_lt 0 0
  have hsupp : Function.support φ ⊆ Set.Icc (-M) M := by
    rw [← Real.closedBall_zero_eq_Icc]; exact hsubball
  -- The continuous parametrization `p : ↥K → ℝ`.
  set p : ↥K → ℝ := fun x : ↥K => lam * (⟪w, (x : E)⟫ + b) + c with hp
  have hpc : Continuous p := by rw [hp]; fun_prop
  -- Its range is compact (continuous image of compact `↥K`).
  have hScpt : IsCompact (Set.range p) := isCompact_range hpc
  -- Uniform Riemann-sum convergence on the compact range (a.e.-continuous core).
  have huS := UniformRiemannConvolution.tendstoUniformly_riemannSum_aeContinuous
    hσ.locBdd hσ.discNull hφ.continuous hM hsupp hScpt
  -- Transport to uniform-on-univ of `↥K` via the parametrization.
  have huniv : TendstoUniformlyOn
      (fun m (x : ↥K) => UniformRiemannConvolution.riemannSum σ φ M m (p x))
      (fun x : ↥K => mollify σ φ (p x)) Filter.atTop Set.univ := by
    have hcomp := huS.comp p
    rwa [Set.preimage_range] at hcomp
  exact mollify_ridge_mem_T_of_uniformRiemann M K w b lam c hcont huniv

end UniversalApproximation.Leshno
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/


/-! # Powers of linear functionals span the homogeneous polynomials

Intended Mathlib home: `Mathlib/LinearAlgebra/Polynomial` / `Mathlib/RingTheory/MvPolynomial`
(polarization; confirm with maintainers).

This is the polarization identity for symmetric tensors, phrased at the level of polynomial
*functions* on `Fin n → ℝ`. As of the toolchain pin (`v4.32.0-rc1`) no off-the-shelf statement
was found via `lean_leansearch`/`lean_loogle`. The closest existing material is
`MvPolynomial.homogeneousSubmodule` (the submodule of homogeneous polynomials of a given degree),
`MvPolynomial.homogeneousSubmodule_eq_finsupp_supported`, and `MvPolynomial.evalₗ`
(`MvPolynomial.evalₗ_apply : evalₗ K σ p e = eval e p`), all of which we reuse to phrase the
right-hand side; none of them give the "powers of linear forms span" statement directly, so it is
proved here from scratch (see `ridgePow_span` for the proof outline).

## Choice of right-hand side

The left-hand side is the span of the *functions* `x ↦ (∑ i, a i * x i) ^ k`, so the right-hand
side must also be a `Submodule ℝ ((Fin n → ℝ) → ℝ)`. We take it to be the image, under the
evaluation-as-a-function linear map `MvPolynomial.evalₗ ℝ (Fin n) : MvPolynomial (Fin n) ℝ →ₗ[ℝ]
(Fin n → ℝ) → ℝ`, of the canonical Mathlib submodule of homogeneous degree-`k` polynomials
`MvPolynomial.homogeneousSubmodule (Fin n) ℝ k`. -/


namespace RidgePowersSpan

open MvPolynomial

variable {n : ℕ}

/-- The linear form polynomial `∑ i, C (a i) * X i`. -/
private noncomputable def linForm (a : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, C (a i) * X i

/-- The ridge-power polynomial `(∑ i, C (a i) * X i) ^ k`. -/
private noncomputable def ridgePoly (k : ℕ) (a : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  (linForm a) ^ k

private theorem linForm_isHomogeneous (a : Fin n → ℝ) : (linForm a).IsHomogeneous 1 := by
  unfold linForm
  apply IsHomogeneous.sum
  intro i _
  simpa using isHomogeneous_C_mul_X (a i) i

private theorem ridgePoly_isHomogeneous (k : ℕ) (a : Fin n → ℝ) :
    (ridgePoly k a).IsHomogeneous k := by
  unfold ridgePoly
  simpa using (linForm_isHomogeneous a).pow k

private theorem eval_ridgePoly (k : ℕ) (a x : Fin n → ℝ) :
    eval x (ridgePoly k a) = (∑ i, a i * x i) ^ k := by
  unfold ridgePoly linForm
  simp

/-- The "diagonal scaling" algebra hom `X i ↦ C (a i) * X i`. -/
private noncomputable def scaleHom (a : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval (fun i => C (a i) * X i)

/-- `scaleHom` scales the coefficient of `monomial e` by `∏ i, a i ^ e i`. -/
private theorem coeff_scaleHom (a : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) (e : Fin n →₀ ℕ) :
    coeff e (scaleHom a p) = (∏ i, a i ^ e i) * coeff e p := by
  unfold scaleHom
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [aeval_monomial]
    have hprod : (d.prod fun i k => (C (a i) * X i) ^ k)
        = monomial d (∏ i, a i ^ d i) := by
      rw [Finsupp.prod]
      simp only [mul_pow, ← C_pow]
      rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
      congr 1
      rw [Finset.prod_subset (Finset.subset_univ _)]
      intro x _ hx
      simp only [Finsupp.mem_support_iff, not_not] at hx
      rw [hx, pow_zero]
    rw [hprod, algebraMap_eq, C_mul_monomial, coeff_monomial, coeff_monomial]
    by_cases h : d = e
    · subst h; simp; ring
    · simp [h]
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

private theorem scaleHom_ridgePoly (k : ℕ) (a : Fin n → ℝ) :
    scaleHom a (ridgePoly k 1) = ridgePoly k a := by
  unfold scaleHom ridgePoly linForm
  rw [map_pow]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_mul, aeval_C, aeval_X]
  simp

/-- `coeff d (ridgePoly k a) = (∏ i, a i ^ d i) * coeff d (ridgePoly k 1)`. -/
private theorem coeff_ridgePoly (k : ℕ) (a : Fin n → ℝ) (d : Fin n →₀ ℕ) :
    coeff d (ridgePoly k a) = (∏ i, a i ^ d i) * coeff d (ridgePoly k 1) := by
  rw [← scaleHom_ridgePoly k a, coeff_scaleHom]

/-- The coefficient of `ridgePoly k 1` at `d` is the (nonzero) multinomial coefficient. -/
private theorem coeff_ridgePoly_one (k : ℕ) (d : Fin n →₀ ℕ) (hd : d.degree = k) :
    coeff d (ridgePoly k 1) = (Nat.multinomial Finset.univ d : ℝ) := by
  unfold ridgePoly linForm
  simp only [Pi.one_apply, map_one, one_mul]
  rw [Finset.sum_pow_eq_sum_piAntidiag, coeff_sum]
  simp_rw [← C_eq_coe_nat, MvPolynomial.coeff_C_mul, MvPolynomial.prod_X_pow, coeff_monomial]
  have hmem : (⇑d) ∈ Finset.univ.piAntidiag k := by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    rw [← Finsupp.degree_eq_sum, hd]
  have hind : (Finsupp.indicator Finset.univ fun i (_ : i ∈ Finset.univ) => (⇑d) i) = d := by
    ext i; simp [Finsupp.indicator_apply]
  rw [Finset.sum_eq_single (⇑d)]
  · rw [if_pos hind, mul_one]
  · intro x _ hxd
    rw [if_neg, mul_zero]
    intro hcontra
    apply hxd
    ext i
    have := congrArg (fun (g : Fin n →₀ ℕ) => g i) hcontra
    simpa [Finsupp.indicator_apply] using this
  · intro hcontra; exact absurd hmem hcontra

/-! ## Private sub-lemmas for `ridgePoly_span` -/

/-- The support of `ridgePoly k a` is contained in the support of `ridgePoly k 1`. -/
private theorem ridgePoly_support_subset (k : ℕ) (a : Fin n → ℝ) :
    (ridgePoly k a).support ⊆ (ridgePoly k 1).support := by
  intro e he
  rw [MvPolynomial.mem_support_iff]
  rw [MvPolynomial.mem_support_iff, coeff_ridgePoly] at he
  exact fun h => he (by rw [h, mul_zero])

/-- `f (ridgePoly k a)` expands as a finite sum over the support `T` of `ridgePoly k 1`,
with coefficients `coeff e (ridgePoly k a) * f (monomial e 1)`. -/
private theorem dual_ridgePoly_eq_sum (k : ℕ) (f : Module.Dual ℝ (MvPolynomial (Fin n) ℝ))
    (a : Fin n → ℝ) :
    f (ridgePoly k a)
      = ∑ e ∈ (ridgePoly k 1).support,
          coeff e (ridgePoly k a) * f (monomial e 1) := by
  conv_lhs => rw [ridgePoly, ← ridgePoly, MvPolynomial.as_sum (ridgePoly k a)]
  rw [Finset.sum_subset (ridgePoly_support_subset k a)]
  · rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [show (monomial e) (coeff e (ridgePoly k a))
          = coeff e (ridgePoly k a) • monomial e 1 by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  · intro e _ he
    rw [MvPolynomial.notMem_support_iff] at he
    rw [he, map_zero]

/-- The witness polynomial `P = ∑ e ∈ T, monomial e (f (monomial e 1) * coeff e (ridgePoly k 1))`
evaluates at `a` to `f (ridgePoly k a)`. -/
private theorem eval_witness_poly (k : ℕ) (f : Module.Dual ℝ (MvPolynomial (Fin n) ℝ))
    (a : Fin n → ℝ) :
    eval a (∑ e ∈ (ridgePoly k 1).support,
        monomial e (f (monomial e 1) * coeff e (ridgePoly k 1)))
      = f (ridgePoly k a) := by
  rw [dual_ridgePoly_eq_sum k f a, map_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [MvPolynomial.eval_monomial, coeff_ridgePoly k a e,
    Finsupp.prod_fintype _ _ (fun i => pow_zero (a i))]
  ring

/-- Any exponent `d` of degree `k` lies in the support of `ridgePoly k 1`. -/
private theorem degree_k_mem_ridgePoly_support (k : ℕ) (d : Fin n →₀ ℕ) (hd : d.degree = k) :
    d ∈ (ridgePoly k 1).support := by
  rw [MvPolynomial.mem_support_iff, coeff_ridgePoly_one k d hd]
  exact_mod_cast (Nat.multinomial_pos Finset.univ d).ne'

/-- The polynomial-level polarization identity: the powers of linear forms span (over ℝ) the
homogeneous degree-`k` polynomials. -/
private theorem ridgePoly_span (k : ℕ) :
    Submodule.span ℝ (Set.range (ridgePoly (n := n) k))
      = MvPolynomial.homogeneousSubmodule (Fin n) ℝ k := by
  set W := Submodule.span ℝ (Set.range (ridgePoly (n := n) k)) with hW
  set H := MvPolynomial.homogeneousSubmodule (Fin n) ℝ k with hH
  have hle : W ≤ H := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ridgePoly_isHomogeneous k a
  -- It suffices to show the dual annihilators agree.
  rw [← Subspace.dualAnnihilator_inj]
  refine le_antisymm ?_ (Submodule.dualAnnihilator_anti hle)
  -- Any functional `f` annihilating all `ridgePoly k a` annihilates every degree-`k` monomial.
  intro f hf
  rw [Submodule.mem_dualAnnihilator] at hf ⊢
  -- Reduce `H` to the span of degree-`k` monomials.
  intro p hp
  rw [hH, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hp
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨d, hd, rfl⟩ := h
    simp only [Set.mem_setOf_eq] at hd
    -- `f (monomial d 1) = 0` for `d.degree = k`.
    change f (monomial d 1) = 0
    -- Build the witness polynomial whose evaluation at `a` equals `f (ridgePoly k a)`.
    set T := (ridgePoly k (1 : Fin n → ℝ)).support with hT
    set P : MvPolynomial (Fin n) ℝ :=
      ∑ e ∈ T, monomial e (f (monomial e 1) * coeff e (ridgePoly k 1)) with hP
    -- `P` vanishes identically (every `ridgePoly k a` is annihilated by `f`).
    have hP0 : P = 0 := by
      apply MvPolynomial.funext
      intro a
      rw [eval_witness_poly k f a, map_zero]
      exact hf _ (Submodule.subset_span ⟨a, rfl⟩)
    -- Read off the coefficient at `d` from `P = 0`.
    have hdT : d ∈ T := degree_k_mem_ridgePoly_support k d hd
    have hcoeff : coeff d P = f (monomial d 1) * coeff d (ridgePoly k 1) := by
      rw [hP, coeff_sum, Finset.sum_eq_single d]
      · rw [coeff_monomial, if_pos rfl]
      · intro e _ hed; rw [coeff_monomial, if_neg hed]
      · intro h; exact absurd hdT h
    rw [hP0, coeff_zero] at hcoeff
    have hne : coeff d (ridgePoly k 1) ≠ 0 := by
      rw [coeff_ridgePoly_one k d hd]
      exact_mod_cast (Nat.multinomial_pos Finset.univ d).ne'
    exact (mul_eq_zero.mp hcoeff.symm).resolve_right hne
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- The powers `x ↦ (∑ i, a i * x i) ^ k`, ranging over `a : Fin n → ℝ`, span (over ℝ) the space
of homogeneous polynomial functions of degree `k` on `Fin n → ℝ` (polarization of symmetric
tensors). Needed for the Leshno ridge-function step; cf. Leshno et al. 1993 / Pinkus, Acta
Numerica 1999, Thm 3.1.

The right-hand side is the image of `MvPolynomial.homogeneousSubmodule (Fin n) ℝ k` under the
evaluation linear map `MvPolynomial.evalₗ ℝ (Fin n)`; see the file docstring for the rationale.

Proof: the statement is transported (via `Submodule.map_span` and `evalₗ`) from the polynomial-
level identity `ridgePoly_span`, which says that the powers `(∑ i, C (a i) * X i) ^ k` span
`homogeneousSubmodule k` in `MvPolynomial (Fin n) ℝ`. The easy inclusion uses
`IsHomogeneous.{sum,pow}`; the hard inclusion is the polarization/duality argument: a functional
annihilating every power gives, via `MvPolynomial.funext` over the infinite field ℝ, a polynomial
in `a` that vanishes identically, forcing each monomial coefficient (a nonzero multinomial,
`Nat.multinomial_pos`) times the functional's value to be zero — so the functional annihilates
every degree-`k` monomial. Equality of dual annihilators then gives the inclusion via
`Subspace.dualAnnihilator_inj`. -/
theorem ridgePow_span (k : ℕ) :
    Submodule.span ℝ
        (Set.range fun a : Fin n → ℝ =>
          (fun x : Fin n → ℝ => (∑ i, a i * x i) ^ k))
      = Submodule.map (MvPolynomial.evalₗ ℝ (Fin n))
          (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) := by
  rw [← ridgePoly_span k, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext g
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by funext x; rw [evalₗ_apply]; exact eval_ridgePoly k a x⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by funext x; rw [evalₗ_apply]; exact (eval_ridgePoly k a x).symm⟩

end RidgePowersSpan
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/

/-! # Ridge lift: univariate density ⇒ multivariate density.

Given a univariate-density hypothesis `UnivariateDense σ` (every continuous function on a compact
`I ⊆ ℝ` is approximable by `genSpan σ I`, i.e. `T σ I = ⊤`), we lift it to the multivariate
setting: every continuous ridge `x ↦ h ⟪a, x⟫` lands in `T σ K` (`ridge_mem_T`), and consequently
`T σ K = ⊤` for every compact `K ⊆ ℝⁿ` (`ridge_density`).
-/

namespace UniversalApproximation.Leshno

open scoped RealInnerProductSpace
open Topology RidgePowersSpan

variable {n : ℕ}

/-- Univariate density: every continuous function on a compact `I ⊆ ℝ` is approximable by
`genSpan σ I`. (Here `E = ℝ`, so `⟪w, x⟫ = w * x`.) -/
def UnivariateDense (σ : ℝ → ℝ) : Prop :=
  ∀ (I : Set ℝ), IsCompact I → T σ I = ⊤

/-- Core ridge-transfer lemma. If the ridge image `{⟪a, x⟫ : x ∈ K}` is contained in a *compact*
set `I ⊆ ℝ`, then `x ↦ h ⟪a, x⟫` is approximable by `genSpan σ K`. The compactness of `I` is what
lets us invoke `UnivariateDense σ` (density on compact univariate sets). -/
theorem approxByGen_ridge_of_compact_image {σ : ℝ → ℝ} (hσu : UnivariateDense σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) (h : C(ℝ, ℝ))
    {I : Set ℝ} (hI : IsCompact I) (hsub : ∀ x ∈ K, (⟪a, x⟫ : ℝ) ∈ I) :
    ApproxByGen σ K (fun x : ↥K => h ⟪a, (x : EuclideanSpace ℝ (Fin n))⟫) := by
  -- The map `φ : ↥K → ↥I` sending `x ↦ ⟪a, x⟫`.
  set φ : ↥K → ↥I := fun x => ⟨⟪a, (x : EuclideanSpace ℝ (Fin n))⟫, hsub x x.2⟩ with hφ
  -- The precomposition linear map `Φ : (↥I → ℝ) →ₗ[ℝ] (↥K → ℝ)`.
  set Φ : (↥I → ℝ) →ₗ[ℝ] (↥K → ℝ) := LinearMap.funLeft ℝ ℝ φ with hΦ
  -- `Φ` carries each univariate generator into `genSpan σ K`.
  have hgen : ∀ wb : ℝ × ℝ, Φ (genFun σ wb.1 wb.2) ∈ genSpan σ K := by
    rintro ⟨w, b⟩
    have heq : Φ (genFun σ w b)
        = (fun x : ↥K => σ (w * (⟪a, (x : EuclideanSpace ℝ (Fin n))⟫ + 0) + b)) := by
      funext x
      simp only [hΦ, LinearMap.funLeft_apply, genFun, hφ]
      have : (⟪w, (φ x : ℝ)⟫ : ℝ) = w * (φ x : ℝ) := by
        simp [RCLike.inner_apply, mul_comm]
      rw [this]
      simp [hφ]
    rw [heq]
    exact genFun_reparam_mem σ K w a 0 b
  -- Hence `Φ` carries `genSpan σ I` into `genSpan σ K`.
  have hmap : ∀ g ∈ genSpan σ I, Φ g ∈ genSpan σ K := by
    intro g hg
    have him := Submodule.apply_mem_span_image_of_mem_span (R := ℝ) (R₂ := ℝ) Φ
      (s := Set.range fun wb : ℝ × ℝ => genFun σ wb.1 wb.2) hg
    refine Submodule.span_le.mpr ?_ him
    rintro _ ⟨_, ⟨wb, rfl⟩, rfl⟩
    exact hgen wb
  -- `h` viewed on `↥I` lies in `T σ I = ⊤`, hence is `ApproxByGen σ I`.
  have hmemI : (⟨fun s : ↥I => h (s : ℝ), by fun_prop⟩ : C(↥I, ℝ)) ∈ T σ I := by
    rw [hσu I hI]; exact Submodule.mem_top
  -- Now do the ε-transfer.
  intro ε hε
  obtain ⟨g, hg, hgε⟩ := hmemI ε hε
  refine ⟨Φ g, hmap g hg, fun x => ?_⟩
  have hval : Φ g x = g (φ x) := rfl
  rw [hval]
  have := hgε (φ x)
  simpa [hφ] using this

/-- Every continuous ridge `x ↦ h ⟪a, x⟫` lands in `T σ K` (for compact `K`). -/
theorem ridge_mem_T {σ : ℝ → ℝ} (hσu : UnivariateDense σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (a : EuclideanSpace ℝ (Fin n)) (h : C(ℝ, ℝ)) :
    (⟨fun x : ↥K => h ⟪a, (x : EuclideanSpace ℝ (Fin n))⟫, by fun_prop⟩ : C(↥K, ℝ)) ∈ T σ K := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (⟪a, x⟫ : ℝ)) := by fun_prop
  refine approxByGen_ridge_of_compact_image hσu K a h (I := (fun x => (⟪a, x⟫ : ℝ)) '' K)
    (hK.image hcont) ?_
  intro x hx
  exact ⟨x, hx, rfl⟩

/-- The same continuous core, but realised as a submodule of *plain* functions `↥K → ℝ`. It is
defeq, on the carrier, to `T σ K`, but lives in `↥K → ℝ`, which lets us absorb spans of (possibly
unbundled) functions before re-bundling. -/
def Tplain (σ : ℝ → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ ((↥K) → ℝ) where
  carrier := {f | ApproxByGen σ K f}
  add_mem' ha hb := ApproxByGen.add ha hb
  zero_mem' := approxByGen_zero _ _
  smul_mem' c _ ha := ApproxByGen.smul c ha

/-- Bridge: a continuous `h` lies in `T σ K` iff its underlying function lies in `Tplain σ K`. -/
theorem mem_T_iff_mem_Tplain {σ : ℝ → ℝ} {K : Set (EuclideanSpace ℝ (Fin n))} (h : C(↥K, ℝ)) :
    h ∈ T σ K ↔ (h : ↥K → ℝ) ∈ Tplain σ K := Iff.rfl

/-- The inclusion `↥K ↪ (Fin n → ℝ)` reading a point of the subspace as its plain coordinates. -/
private def incl (K : Set (EuclideanSpace ℝ (Fin n))) : ↥K → (Fin n → ℝ) :=
  fun x => (x : EuclideanSpace ℝ (Fin n))

/-- Precomposition with `incl`: `(Fin n → ℝ) → ℝ` functions restricted to `↥K`. -/
private def funLeftIncl (K : Set (EuclideanSpace ℝ (Fin n))) :
    ((Fin n → ℝ) → ℝ) →ₗ[ℝ] (↥K → ℝ) := LinearMap.funLeft ℝ ℝ (incl K)

/-- Coordinate functions `x ↦ xᵢ` as continuous maps on `↥K`. -/
private def coordCM (K : Set (EuclideanSpace ℝ (Fin n))) : Fin n → C(↥K, ℝ) :=
  fun i => ⟨fun x => (x : EuclideanSpace ℝ (Fin n)) i, by fun_prop⟩

/-- Each ridge power `x ↦ ⟪a, x⟫ ^ k` lies, as an unbundled function, in `Tplain σ K`. -/
private theorem ridgePow_mem_Tplain {σ : ℝ → ℝ} (hσu : UnivariateDense σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (a : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (fun x : ↥K => (⟪a, (x : EuclideanSpace ℝ (Fin n))⟫ : ℝ) ^ k) ∈ Tplain σ K := by
  have := ridge_mem_T hσu K hK a ((ContinuousMap.id ℝ) ^ k)
  rw [mem_T_iff_mem_Tplain] at this
  simpa using this

/-- `funLeftIncl` carries each ridge-power generator `x ↦ (∑ i, aᵢ xᵢ) ^ k` into `Tplain σ K`. -/
private theorem funLeftIncl_ridgePow_mem_Tplain {σ : ℝ → ℝ} (hσu : UnivariateDense σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (k : ℕ) (a : Fin n → ℝ) :
    funLeftIncl K (fun x : Fin n → ℝ => (∑ i, a i * x i) ^ k) ∈ Tplain σ K := by
  have h1 := ridgePow_mem_Tplain hσu K hK ((WithLp.equiv 2 (Fin n → ℝ)).symm a) k
  have heq : (funLeftIncl K (fun x : Fin n → ℝ => (∑ i, a i * x i) ^ k))
      = (fun x : ↥K =>
          (⟪(WithLp.equiv 2 (Fin n → ℝ)).symm a, (x : EuclideanSpace ℝ (Fin n))⟫ : ℝ) ^ k) := by
    funext x
    simp only [funLeftIncl, incl, LinearMap.funLeft_apply]
    congr 1
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply, mul_comm]
  rw [heq]; exact h1

/-- `funLeftIncl` carries any homogeneous-degree-`k` polynomial function into `Tplain σ K`,
via the ridge-power span identity `RidgePowersSpan.ridgePow_span`. -/
private theorem funLeftIncl_homogeneous_mem_Tplain {σ : ℝ → ℝ} (hσu : UnivariateDense σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (k : ℕ)
    (q : MvPolynomial (Fin n) ℝ) (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) :
    funLeftIncl K (MvPolynomial.evalₗ ℝ (Fin n) q) ∈ Tplain σ K := by
  have hspan : MvPolynomial.evalₗ ℝ (Fin n) q
      ∈ Submodule.span ℝ
          (Set.range fun a : Fin n → ℝ => (fun x : Fin n → ℝ => (∑ i, a i * x i) ^ k)) := by
    rw [RidgePowersSpan.ridgePow_span k]
    exact Submodule.mem_map_of_mem hq
  have := Submodule.apply_mem_span_image_of_mem_span (R := ℝ) (R₂ := ℝ) (funLeftIncl K)
    (s := Set.range fun a : Fin n → ℝ => (fun x : Fin n → ℝ => (∑ i, a i * x i) ^ k)) hspan
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact funLeftIncl_ridgePow_mem_Tplain hσu K hK k a

/-- Bridge: evaluating a multivariate polynomial at the coordinate maps agrees, as a plain
function `↥K → ℝ`, with `funLeftIncl` applied to its linear evaluation `evalₗ`. -/
private theorem aeval_coordCM_eq_funLeftIncl_evalₗ {K : Set (EuclideanSpace ℝ (Fin n))}
    (p : MvPolynomial (Fin n) ℝ) :
    (⇑(MvPolynomial.aeval (coordCM K) p) : ↥K → ℝ)
      = funLeftIncl K (MvPolynomial.evalₗ ℝ (Fin n) p) := by
  funext x
  simp only [funLeftIncl, incl, LinearMap.funLeft_apply, MvPolynomial.evalₗ_apply]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_mul, MvPolynomial.eval_X]
      change ((MvPolynomial.aeval (coordCM K) p) x) * (coordCM K i x) = _
      rw [hp]; rfl

/-- Every polynomial function on `↥K` (built from the coordinate maps) lies in `T σ K`, obtained
by summing the homogeneous components and transferring each through `funLeftIncl`. -/
private theorem aeval_coordCM_mem_T {σ : ℝ → ℝ} (hσu : UnivariateDense σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval (coordCM K) p ∈ T σ K := by
  rw [mem_T_iff_mem_Tplain, aeval_coordCM_eq_funLeftIncl_evalₗ p]
  have hsum : MvPolynomial.evalₗ ℝ (Fin n) p
      = ∑ k ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.evalₗ ℝ (Fin n) (MvPolynomial.homogeneousComponent k p) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  exact funLeftIncl_homogeneous_mem_Tplain hσu K hK k _
    (MvPolynomial.homogeneousComponent_mem k p)

/-- The ridge density theorem: `T σ K = ⊤` for every compact `K ⊆ ℝⁿ`. -/
theorem ridge_density {σ : ℝ → ℝ} (hσu : UnivariateDense σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    T σ K = ⊤ := by
  haveI := isCompact_iff_compactSpace.mp hK
  -- Every polynomial function lies in `T σ K`.
  have hpoly_mem : ∀ p : MvPolynomial (Fin n) ℝ, MvPolynomial.aeval (coordCM K) p ∈ T σ K :=
    fun p => aeval_coordCM_mem_T hσu K hK p
  -- The subalgebra of polynomial functions.
  set A : Subalgebra ℝ C(↥K, ℝ) := (MvPolynomial.aeval (coordCM K)).range with hA
  -- `A` separates points (its coordinate functions do).
  have hsep : A.SeparatesPoints := by
    intro u v huv
    have hne : (fun i => (u : EuclideanSpace ℝ (Fin n)).ofLp i)
        ≠ (fun i => (v : EuclideanSpace ℝ (Fin n)).ofLp i) := by
      intro hcontra
      exact huv (Subtype.ext (by ext i; exact congrFun hcontra i))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨(coordCM K i : ↥K → ℝ), ⟨coordCM K i, ?_, rfl⟩, ?_⟩
    · exact ⟨MvPolynomial.X i, by simp [coordCM]⟩
    · simpa [coordCM] using hi
  -- `A ⊆ T σ K`.
  have hAle : (A : Set C(↥K, ℝ)) ⊆ (T σ K : Set C(↥K, ℝ)) := by
    rintro f ⟨p, rfl⟩
    exact hpoly_mem p
  -- Stone–Weierstrass + closedness of `T`.
  rw [eq_top_iff]
  intro f _
  have hclosed := T_isClosed σ hK
  have hclF : f ∈ A.topologicalClosure :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hsep f
  have hsubclosure : (A.topologicalClosure : Set C(↥K, ℝ)) ⊆ (T σ K : Set C(↥K, ℝ)) := by
    rw [Subalgebra.topologicalClosure_coe]
    exact closure_minimal hAle hclosed
  exact hsubclosure hclF

end UniversalApproximation.Leshno
end

section
/-
Copyright (c) 2026 Davor Runje. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davor Runje
-/

/-! # The headline Leshno (1993) universal approximation theorem.

This file assembles the top-down scaffold into the headline equivalence:

* `univariate_density` — for an `M`-class non-a.e.-polynomial `σ`, every continuous function on a
  compact `I ⊆ ℝ` is approximable (`T σ I = ⊤`). Proof: mollify `σ` to a smooth non-polynomial
  `g₀` (`exists_nonpoly_mollify`, `contDiff_mollify`), run the smooth derivative engine
  (`smooth_engine`) to fill out the closure of `Sg g₀`, and observe each generator of `Sg g₀` is a
  mollified ridge in `T σ I` (`mollify_ridge_mem_T`), so `T σ I` (being closed, `T_isClosed`)
  contains the whole closure `= ⊤`.
* `leshno_dense` — for an `M`-class non-a.e.-polynomial `σ`, `σ` densely approximates
  (`univariate_density` + `ridge_density` + the reduction `denselyApproximates_of_forall_T_eq_top`).
* `leshno_dense_iff` — the headline equivalence: an `M`-class `σ` densely approximates iff it is
  **not** a.e. a polynomial (`leshno_dense` for `mpr`, the converse `aePolynomial_not_dense` for
  `mp`).
-/

namespace UniversalApproximation.Leshno

open Topology
open scoped RealInnerProductSpace ContDiff

/-- Every generator of the smooth engine's span `Sg (mollify σ φ) I` lies in the continuous core
`T σ I`. A generator `t ↦ mollify σ φ (lb.1 * t + lb.2)` is exactly the dilated/translated ridge of
the mollification with weight `w = 1`, bias `b = 0`, dilation `lb.1`, shift `lb.2`, so
`mollify_ridge_mem_T` (the hard `M`-class core) places it in `T σ I`. -/
private lemma smoothMollify_span_le_T {σ φ : ℝ → ℝ} (hσ : ClassM σ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {I : Set ℝ} (hI : IsCompact I)
    (hcont : Continuous (mollify σ φ)) :
    Sg (mollify σ φ) I hcont ≤ T σ I := by
  rw [Sg, Submodule.span_le]
  rintro _ ⟨lb, rfl⟩
  -- The generator `t ↦ mollify σ φ (lb.1 * t + lb.2)` is the mollified ridge with `w = 1, b = 0`.
  have hridge : Continuous fun t : ↥I =>
      mollify σ φ (lb.1 * (⟪(1 : ℝ), (t : ℝ)⟫ + 0) + lb.2) := by
    have haff : Continuous fun t : ↥I => lb.1 * (⟪(1 : ℝ), (t : ℝ)⟫ + 0) + lb.2 := by
      simp only [RCLike.inner_apply, conj_trivial]; fun_prop
    exact hcont.comp haff
  have hmem := mollify_ridge_mem_T hσ hφ hφc I hI (1 : ℝ) 0 lb.1 lb.2 hridge
  -- The generator equals this mollified ridge (using `⟪(1:ℝ), t⟫ = t`).
  change (⟨fun t : ↥I => mollify σ φ (lb.1 * (t : ℝ) + lb.2), hcont.comp (by fun_prop)⟩
      : C(↥I, ℝ)) ∈ T σ I
  have heq : (⟨fun t : ↥I => mollify σ φ (lb.1 * (t : ℝ) + lb.2), hcont.comp (by fun_prop)⟩
      : C(↥I, ℝ))
      = (⟨fun t : ↥I => mollify σ φ (lb.1 * (⟪(1 : ℝ), (t : ℝ)⟫ + 0) + lb.2), hridge⟩
          : C(↥I, ℝ)) := by
    ext t
    simp
  rw [heq]
  exact hmem

/-- For an `M`-class non-a.e.-polynomial `σ`, every continuous function on a compact `I ⊆ ℝ` is
approximable by `genSpan σ I`, i.e. `T σ I = ⊤`. -/
theorem univariate_density {σ : ℝ → ℝ} (hσ : ClassM σ) (hnp : ¬ IsAEPolynomial σ) :
    UnivariateDense σ := by
  intro I hI
  -- Mollify `σ` to a smooth non-polynomial `g₀`.
  obtain ⟨φ, hφ, hφc, hnp₀⟩ := exists_nonpoly_mollify hσ hnp
  set g₀ : ℝ → ℝ := mollify σ φ with hg₀def
  have hg₀ : ContDiff ℝ ∞ g₀ := contDiff_mollify hσ hφ hφc
  -- The smooth engine fills out the closure of `Sg g₀`.
  have heng : (Sg g₀ I hg₀.continuous).topologicalClosure = ⊤ := smooth_engine hg₀ hnp₀ I hI
  -- Each generator of `Sg g₀` is a mollified ridge living in `T σ I`.
  have hgen_le : Sg g₀ I hg₀.continuous ≤ T σ I :=
    smoothMollify_span_le_T hσ hφ hφc hI hg₀.continuous
  -- `T σ I` is closed and contains `Sg g₀`, so it contains the closure `= ⊤`.
  have hclosed : IsClosed (T σ I : Set C(↥I, ℝ)) := T_isClosed σ hI
  have hle : (Sg g₀ I hg₀.continuous).topologicalClosure ≤ T σ I :=
    Submodule.topologicalClosure_minimal _ hgen_le hclosed
  rw [heng] at hle
  exact top_le_iff.mp hle

/-- For an `M`-class non-a.e.-polynomial `σ`, `σ` densely approximates. -/
theorem leshno_dense {σ : ℝ → ℝ} (hσ : ClassM σ) (hnp : ¬ IsAEPolynomial σ) :
    DenselyApproximates σ :=
  denselyApproximates_of_forall_T_eq_top
    (fun K hK => ridge_density (univariate_density hσ hnp) K hK)


end UniversalApproximation.Leshno
end
end

open MeasureTheory Filter Topology FourierNeuralOperator
namespace AetherLayerSobolev
theorem projection {d : ℕ} {ι : Type} [Fintype ι]
    (σ : ℝ → ℝ) (hσ : IsActivation σ) (s' : ℝ) (hs' : 0 ≤ s') (N : ℕ)
    (m : ℕ) (hm : s' < m) (hσm : ContDiff ℝ m σ)
    (K : Set (TorusFun d ι)) (hK : IsSobolevCompact s' K) (ε : ℝ) (hε : 0 < ε) :
    ∃ Nn : FNO d ι ι, Nn.depth = 1 ∧
      (∀ v, MemSobolev s' v → MemSobolev s' (Nn.eval σ v)) ∧
      ∀ v ∈ K, sobolevNorm s' (fourierProj N v - Nn.eval σ v) ≤ ENNReal.ofReal ε := by apply FourierNeuralOperator.certifiedProjection <;> assumption
end AetherLayerSobolev

section
open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem certifiedReduction {d : ℕ} {ιa ιu : Type} [Fintype ιa] [Fintype ιu]
    (σ : ℝ → ℝ) (hσ : IsActivation σ) (s s' : ℝ) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (m : ℕ) (hm : s' < m) (hσm : ContDiff ℝ m σ) :
    UniversalApproxFNO σ d ιa ιu s 0 → UniversalApproxFNO σ d ιa ιu s s' := by
  exact assemble appendLayer (fun N => smoother N (regularity s' hs' m hm))
where
  partialJet {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ} (F : P × X → ℝ)
      (hF : ContDiff ℝ (r+1 : ℕ) F) (u : X) :
      ContDiff ℝ r (fun y : P × X => fderiv ℝ (fun x => F (y.1,x)) y.2 u) := by
    let f := fun (y : P × X) (x : X) => F (y.1,x)
    have hf : ContDiff ℝ (r+1 : ℕ) (Function.uncurry f) :=
      hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (hf.fderiv (f := f) contDiff_snd (by simp)).clm_apply contDiff_const
  continuousJet {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] (u : X) (l : ℕ)
      (F : P × X → ℝ) (hF : ContDiff ℝ l F) : Continuous (fun y : P × X =>
        (fun (f : X → ℝ) x => fderiv ℝ f x u)^[l] (fun x => F (y.1,x)) y.2) := by
    induction l generalizing F with
    | zero => exact hF.continuous
    | succ l ih =>
      exact ih _ (partialJet F hF u)
  halfSquare (z : ENNReal) : (z ^ ((1 : ℝ)/2))^2 = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  uniformZero {P X : Type} [UniformSpace P] [WeaklyLocallyCompactSpace P]
      [UniformSpace X] {B : Set X} (hB : IsCompact B) (g : P → B → ℝ)
      (hg : Continuous (Function.uncurry g)) (p : P) (hz : ∀ x, g p x = 0)
      (b : ℝ) (hb : 0 < b) : ∀ᶠ y in 𝓝 p, ∀ x, |g y x| ≤ b := by
    letI : CompactSpace B := isCompact_iff_compactSpace.1 hB
    filter_upwards [Metric.tendstoUniformly_iff.mp (Continuous.tendstoUniformly g hg p) b hb] with y hy
    intro x
    simpa only [hz,Real.dist_eq,zero_sub,abs_neg] using (hy x).le
  charSmooth {p : ℕ} (k : Fin p → ℤ) : ContDiff ℝ ⊤ (fourierChar k) := by
    have hp : ContDiff ℝ ⊤ (pairing k) :=
      ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hp).mul contDiff_const)
  coeffInt {d : ℕ} {ι : Type} (v : TorusFun d ι) (hv : MemL2 v) (k : Fin d → ℤ) (i : ι) :
      Integrable (fun x => (v x i : ℂ) * fourierChar (-k) x) (torusMeasure d) := by
    letI : IsFiniteMeasure (torusMeasure d) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    exact ((hv i).integrable (by norm_num)).ofReal.mul_bdd (charSmooth (-k)).continuous.aestronglyMeasurable
      (c := 1) (ae_of_all _ fun x => by simp only [fourierChar, Complex.norm_exp_ofReal_mul_I, Std.le_refl])
  coeffSub {d : ℕ} {ι : Type} (v w : TorusFun d ι) (hv : MemL2 v) (hw : MemL2 w) (k : Fin d → ℤ) (i : ι) :
      fourierCoeff (v-w) k i = fourierCoeff v k i - fourierCoeff w k i := by
    simp only [fourierCoeff,Pi.sub_apply,Complex.ofReal_sub,sub_mul]
    rw [integral_sub (coeffInt v hv k i) (coeffInt w hw k i),mul_sub]
  smoother (N : ℕ) {ι : Type} [Fintype ι]
      (reg : let T := 2 * Real.pi
      let D := fun (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) => fderiv ℝ f x (Pi.single j 1)
      let U := (d : ℝ)^((m : ℝ)-1)
      let V := T^d/2
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) → MemSobolev s' v) ∧
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) →
        ∀ b : ℝ, 0 ≤ b → (∀ i x, x ∈ torusBox d → |v x i| ≤ b) →
        (∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) →
        sobolevNorm s' v ≤ (ENNReal.ofReal (V*(Fintype.card ι:ℝ)*(2+U*d)*b^2))^((1:ℝ)/2))) (K : Set (TorusFun d ι))
      (hK : IsSobolevCompact 0 K) (ε : ℝ) (hε : 0 < ε) :
      ∃ α β γ : ℝ, let F := fun (v : TorusFun d ι) x i =>
          (σ (α + β * fourierProj N v x i) - σ α)/γ
        ; SobolevContinuous 0 s' F ∧ ∀ v ∈ K, sobolevNorm s' (fourierProj N v - F v) ≤ ENNReal.ofReal ε := by
    clear * - d ι σ hσ s' hs' N m hm hσm reg K hK ε hε
    classical
    have coeffBound (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) :
        ENNReal.ofReal ((2 * Real.pi)^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^(0:ℝ))) *
          (‖fourierCoeff v k i‖₊ : ENNReal)^2 ≤ (sobolevNorm 0 v)^2 := by
      unfold sobolevNorm
      rw [halfSquare]
      apply le_trans _ (ENNReal.le_tsum k)
      exact mul_le_mul' (le_refl _) (Finset.single_le_sum (f := fun j =>
        (‖fourierCoeff v k j‖₊ : ENNReal)^2) (fun j _ => bot_le) (Finset.mem_univ i))
    let T : ℝ := 2*Real.pi
    have hT : 0 < T := Real.two_pi_pos
    let C := ↥(freqBox d N) → ι → ℂ
    let c : TorusFun d ι → C := fun v k i => fourierCoeff v k.val i
    have coeffLim (v : ℕ → TorusFun d ι) (w : TorusFun d ι) (hv : ∀ n, MemL2 (v n))
        (hw : MemL2 w) (hlim : Tendsto (fun n => sobolevNorm 0 (v n - w)) atTop (𝓝 0)) :
        Tendsto (fun n => c (v n)) atTop (𝓝 (c w)) := by
      apply tendsto_pi_nhds.2
      intro k
      apply tendsto_pi_nhds.2
      intro i
      apply Metric.tendsto_nhds.2
      intro δ hδ
      let W := T^d / 2 * (1 + (∑ j, (k.val j : ℝ)^2)^(0:ℝ))
      have hW : 0 < W := by dsimp [W]; positivity
      have H := hlim.eventually_lt_const (show (0 : ENNReal) < ENNReal.ofReal (Real.sqrt W * δ)
        from ENNReal.ofReal_pos.mpr (mul_pos (Real.sqrt_pos.2 hW) hδ))
      filter_upwards [H] with n hn
      rw [dist_eq_norm]
      change ‖fourierCoeff (v n) k.val i - fourierCoeff w k.val i‖ < δ
      rw [← coeffSub _ _ (hv n) hw]
      let z := fourierCoeff (v n - w) k.val i
      change ‖z‖ < δ
      have hh := (coeffBound (v n-w) k.val i).trans_lt (show _ ^ (2:ℕ) < ENNReal.ofReal (Real.sqrt W * δ)^2 by
        simpa only [ENNReal.rpow_natCast] using ENNReal.rpow_lt_rpow hn (show 0 < ((2:ℕ):ℝ) by norm_num))
      change ENNReal.ofReal W * (‖z‖₊ : ENNReal)^2 < _ at hh
      rw [show (‖z‖₊ : ENNReal) = ENNReal.ofReal ‖z‖ from (ofReal_norm z).symm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hW.le,
        ← ENNReal.ofReal_pow (mul_pos (Real.sqrt_pos.2 hW) hδ).le] at hh
      have h := ENNReal.ofReal_lt_ofReal_iff'.mp hh
      rw [mul_pow, Real.sq_sqrt hW.le] at h
      have hs := lt_of_mul_lt_mul_left h.1 hW.le
      nlinarith only [hs,norm_nonneg z,hδ]
    have compactCoeffs : IsCompact (c '' K) := by
      apply isCompact_iff_isSeqCompact.2
      intro u hu
      choose v hv hc using hu
      obtain ⟨w,hw,φ,hφ,hlim⟩ := hK.2 v hv
      refine ⟨c w,⟨w,hw,rfl⟩,φ,hφ,?_⟩
      change Tendsto (fun n => u (φ n)) _ _
      simpa only [hc] using
        coeffLim (fun n => v (φ n)) w (fun n => (hK.1 _ (hv _)).1) (hK.1 _ hw).1 hlim
    let poly (z : C) (x : Fin d → ℝ) (i : ι) :=
      (∑ k : ↥(freqBox d N), z k i * fourierChar k.val x).re
    have poly_eq (v : TorusFun d ι) (x i) : poly (c v) x i = fourierProj N v x i := by
      unfold poly c fourierProj
      exact congrArg Complex.re (Finset.sum_coe_sort (freqBox d N) (fun k => fourierCoeff v k i * fourierChar k x))
    have polySmooth (i : ι) : ContDiff ℝ ⊤ (fun y : C × (Fin d → ℝ) => poly y.1 y.2 i) := by
      apply Complex.reCLM.contDiff.comp
      exact ContDiff.sum fun k _ => ((contDiff_apply_apply ℝ ℂ k i).comp contDiff_fst).mul
        ((charSmooth k.val).comp contDiff_snd)
    exact parameterSmoother N reg K ε hε c poly poly_eq polySmooth coeffLim compactCoeffs
  parameterSmoother {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [WeaklyLocallyCompactSpace C] (N : ℕ) {ι : Type} [Fintype ι]
      (reg : let T := 2 * Real.pi
      let D := fun (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) => fderiv ℝ f x (Pi.single j 1)
      let U := (d : ℝ)^((m : ℝ)-1)
      let V := T^d/2
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) → MemSobolev s' v) ∧
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) →
        ∀ b : ℝ, 0 ≤ b → (∀ i x, x ∈ torusBox d → |v x i| ≤ b) →
        (∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) →
        sobolevNorm s' v ≤ (ENNReal.ofReal (V*(Fintype.card ι:ℝ)*(2+U*d)*b^2))^((1:ℝ)/2))) (K : Set (TorusFun d ι))
      (ε : ℝ) (hε : 0 < ε)
      (c : TorusFun d ι → C) (poly : C → TorusFun d ι)
      (poly_eq : ∀ v x i, poly (c v) x i = fourierProj N v x i)
      (polySmooth : ∀ i, ContDiff ℝ ⊤ (fun y : C × (Fin d → ℝ) => poly y.1 y.2 i))
      (coeffLim : ∀ (v : ℕ → TorusFun d ι) (w : TorusFun d ι), (∀ n, MemL2 (v n)) →
        MemL2 w → Tendsto (fun n => sobolevNorm 0 (v n-w)) atTop (𝓝 0) →
        Tendsto (fun n => c (v n)) atTop (𝓝 (c w)))
      (compactCoeffs : IsCompact (c '' K)) :
      ∃ α β γ : ℝ, let F := fun (v : TorusFun d ι) x i =>
          (σ (α + β * fourierProj N v x i) - σ α)/γ
        ; SobolevContinuous 0 s' F ∧ ∀ v ∈ K, sobolevNorm s' (fourierProj N v - F v) ≤ ENNReal.ofReal ε := by
    classical
    have hd : ∃ x, deriv σ x ≠ 0 := by
      by_contra! hz
      have hdiff : Differentiable ℝ σ := hσ.2.2.differentiable (by norm_num)
      exact hσ.1 ⟨Polynomial.C (σ 0), fun x => by
        simpa only [Polynomial.eval_C] using is_const_of_deriv_eq_zero hdiff hz x 0⟩
    obtain ⟨a,ha⟩ := hd
    have projSmooth (v : TorusFun d ι) (i : ι) :
        ContDiff ℝ m (fun x => fourierProj N v x i) := by
      apply Complex.reCLM.contDiff.comp
      exact ContDiff.sum fun k _ => contDiff_const.mul ((charSmooth k).of_le le_top)
    have outputSmooth (h : ℝ) (v : TorusFun d ι) (i : ι) :
        ContDiff ℝ m (fun x => (σ (a + h * fourierProj N v x i) - σ a) /
          (h * deriv σ a)) := by
      exact ((hσm.comp (contDiff_const.add (contDiff_const.mul (projSmooth v i)))).sub
        contDiff_const).div_const _
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := Real.two_pi_pos
    let D {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :=
      fderiv ℝ f x (Pi.single j 1)
    let U := (d : ℝ)^((m : ℝ)-1)
    let V := T^d / 2
    have hu : 0 ≤ U := by dsimp [U]; positivity
    have hv0 : 0 ≤ V := by dsimp [V]; positivity
    obtain ⟨smoothMem,energyBound⟩ := reg
    have projPeriodic (j : Fin d) (x : Fin d → ℝ) (v : TorusFun d ι) (i : ι) :
        fourierProj N v (x + Pi.single j T) i = fourierProj N v x i := by
      have H (k : Fin d → ℤ) : fourierChar k (x + Pi.single j T) = fourierChar k x := by
        unfold fourierChar pairing
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add,
          add_mul, Complex.exp_add]
        have hs : (∑ l, (k l : ℝ) * (Pi.single j T : Fin d → ℝ) l) = k j * T := by
          simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hs]
        have h : (((k j : ℝ) * T : ℝ) : ℂ) * Complex.I = k j * (2 * Real.pi * Complex.I) := by
          dsimp [T]; push_cast; ring
        rw [h,Complex.exp_int_mul_two_pi_mul_I,mul_one]
      unfold fourierProj
      simp_rw [H]
    have outputMem (h : ℝ) (v : TorusFun d ι) : MemSobolev s' (fun x i =>
        (σ (a + h * fourierProj N v x i) - σ a) / (h * deriv σ a)) :=
      smoothMem _ (outputSmooth h v) (fun i j x => by rw [projPeriodic])
    let err (h : ℝ) (z : C) (x : Fin d → ℝ) (i : ι) :=
      poly z x i - (σ (a + h * poly z x i) - σ a) / (h * deriv σ a)
    have gradError (h : ℝ) (hh : h ≠ 0) (z : C) (x u : Fin d → ℝ) (i : ι) :
        fderiv ℝ (fun y => err h z y i) x u =
          (1 - deriv σ (a+h*poly z x i) / deriv σ a) * fderiv ℝ (fun y => poly z y i) x u := by
      let f := fun y => poly z y i
      have hf : DifferentiableAt ℝ f x :=
        ((polySmooth i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp only [ne_eq, WithTop.top_ne_zero, not_false_eq_true]) x
      have hσ' := ((hσ.2.2.differentiable (by norm_num)) (a + h * f x)).hasDerivAt
      have hinner := ((hf.hasFDerivAt.const_mul h).const_add a)
      have hout := ((hσ'.comp_hasFDerivAt x hinner).sub_const (σ a)).mul_const (h * deriv σ a)⁻¹
      have hd := (hf.hasFDerivAt.sub hout).fderiv
      simp only [err,div_eq_mul_inv]
      apply (congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L u) hd).trans
      simp only [mul_inv_rev, sub_apply, smul_apply, smul_eq_mul, f]
      field_simp [hh,ha] <;> ring
    let X := Fin d → ℝ
    let Y := (ℝ × C) × X
    have jetsZero (j : Fin d) (l : ℕ) : (D j)^[l] (fun _ : X => (0:ℝ)) = fun _ => 0 := by
      induction l with
      | zero => rfl
      | succ l ih => rw [Function.iterate_succ_apply']; simp only [ih, fderiv_fun_const, Pi.zero_apply, zero_apply, D]
    have derivFamily (j : Fin d) (i : ι) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h ≠ 0, ∀ z x, G ((h,z),x) = (D j)^[m] (fun y => err h z y i) x := by
      obtain ⟨r,hr⟩ : ∃ r, m = r+1 := by
        cases m with
        | zero => norm_num at hm; linarith
        | succ n => exact ⟨n,rfl⟩
      let F (y : Y) := (1 - deriv σ (a + y.1.1 * poly y.1.2 y.2 i) / deriv σ a) *
        D j (fun x => poly y.1.2 x i) y.2
      have P : ContDiff ℝ (r+1 : ℕ) (fun y : Y => poly y.1.2 y.2 i) :=
        ((polySmooth i).of_le le_top).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
      have S : ContDiff ℝ r (deriv σ) := (contDiff_succ_iff_deriv.mp (by simpa only [hr, Nat.cast_add, Nat.cast_one] using hσm : ContDiff ℝ (↑r+1) σ)).2.2
      have hF : ContDiff ℝ r F := by
        apply ContDiff.mul _ (partialJet _ P (Pi.single j 1))
        apply contDiff_const.sub
        apply ContDiff.div_const
        exact S.comp (contDiff_const.add ((contDiff_fst.comp contDiff_fst).mul (P.of_le (by simp only [Nat.cast_add, Nat.cast_one, self_le_add_right]))))
      let G := fun y : Y => (D j)^[r] (fun x => F (y.1,x)) y.2
      refine ⟨G,continuousJet (Pi.single j 1) r F hF,?_,fun h hh z x => ?_⟩
      · intro z x
        simp only [G,F,zero_mul,add_zero,div_self ha,sub_self]
        exact congrFun (jetsZero j r) x
      change (D j)^[r] (fun x => F ((h,z),x)) x = _
      rw [hr,Function.iterate_succ_apply]
      apply congrArg (fun f => (D j)^[r] f x)
      funext y
      exact (gradError h hh z y (Pi.single j 1) i).symm
    have zeroFamily (i : ι) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h ≠ 0, ∀ z x, G ((h,z),x) = err h z x i := by
      let F (y : Y) := poly y.1.2 y.2 i * (1 - dslope σ a (a + y.1.1 * poly y.1.2 y.2 i) / deriv σ a)
      have hc : Continuous (dslope σ a) := by
        apply continuous_iff_continuousAt.2
        intro x
        rcases eq_or_ne x a with rfl | hn
        · exact continuousAt_dslope_same.2 (hσ.2.2.differentiable (by norm_num) _)
        · exact (continuousAt_dslope_of_ne hn).2 hσ.2.2.continuous.continuousAt
      have P : Continuous (fun y : Y => poly y.1.2 y.2 i) :=
        (polySmooth i).continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      refine ⟨F, P.mul (continuous_const.sub ((hc.comp (continuous_const.add
        ((continuous_fst.comp continuous_fst).mul P))).div_const _)),by simp only [zero_mul, add_zero, dslope_same, ne_eq, ha, not_false_eq_true, div_self, sub_self, mul_zero,
    implies_true, F],?_⟩
      intro h hh z x
      have H := sub_smul_dslope σ a (a + h * poly z x i)
      simp only [add_sub_cancel_left, smul_eq_mul] at H
      dsimp [err,F]
      field_simp [hh,ha]
      rw [mul_comm h (poly z x i)] at H
      linarith only [H]
    let L := V * (Fintype.card ι : ℝ) * (2 + U*d)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    let b := ε / (Real.sqrt L + 1)
    have hb : 0 < b := by dsimp [b]; positivity
    have hsmall : (ENNReal.ofReal (L*b^2))^((1 : ℝ)/2) ≤ ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow,Real.sqrt_mul hL,Real.sqrt_sq hb.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp [b]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hε]
    have uniform (G : Y → ℝ) (hG : Continuous G) (hzero : ∀ z x, G ((0,z),x) = 0) :
        ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ c '' K, ∀ x ∈ torusBox d, |G ((h,z),x)| ≤ b := by
      let B := (c '' K) ×ˢ torusBox d
      have hB : IsCompact B := compactCoeffs.prod isCompact_Icc
      let F := fun (h : ℝ) (y : B) => G ((h,y.val.1),y.val.2)
      have hf : Continuous (Function.uncurry F) := by
        apply hG.comp
        exact (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp
          continuous_snd))).prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      filter_upwards [uniformZero hB F hf 0 (fun y => hzero _ _) b hb] with h hh
      exact fun z hz x hx => hh ⟨(z,x),hz,hx⟩
    choose G hG hz hg using zeroFamily
    choose J hJ hj0 hj using derivFamily
    have Ez := Filter.eventually_all.2 (fun i => uniform (G i) (hG i) (hz i))
    have Ej := Filter.eventually_all.2 (fun j => Filter.eventually_all.2
      (fun i => uniform (J j i) (hJ j i) (hj0 j i)))
    have posE : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,h0,hj'⟩ := (Filter.Eventually.and posE
      ((Ez.and Ej).filter_mono nhdsWithin_le_nhds)).exists
    let A := fun (v : TorusFun d ι) x i =>
      (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a)
    have hev (v x i) : A v x i =
        (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a) := rfl
    have hcA : SobolevContinuous 0 s' A := by
      refine ⟨fun v _ => outputMem h v, ?_⟩
      intro w hw r hr
      by_contra! bad
      choose v hv hdist hbad using fun n : ℕ => bad (1/((n:ℝ)+1)) (by positivity)
      have hlim : Tendsto (fun n => sobolevNorm 0 (v n-w)) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (show Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) by
            simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (fun _ => bot_le) (fun n => (hdist n).le)
      have hc := coeffLim v w (fun n => (hv n).1) hw.1 hlim
      let η := r / (2*(Real.sqrt L + 1))
      have hη : 0 < η := by dsimp [η]; positivity
      have hsize : (ENNReal.ofReal (L*η^2))^((1:ℝ)/2) < ENNReal.ofReal r := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul hL, Real.sqrt_sq hη.le]
        apply (ENNReal.ofReal_lt_ofReal_iff hr).2
        dsimp [η]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith only [hr, mul_nonneg hr.le (Real.sqrt_nonneg L)]
      let φ (u : ℝ) := (σ (a+h*u)-σ a)/(h*deriv σ a)
      have hφ : ContDiff ℝ m φ := ((hσm.comp (contDiff_const.add
        (contDiff_const.mul contDiff_id))).sub contDiff_const).div_const _
      let P (i : ι) (y : C × X) := poly y.1 y.2 i
      let g : Y → C × X := fun y => (y.1.2,y.2)
      let g₀ : Y → C × X := fun y => (c w,y.2)
      have hg : ContDiff ℝ m g := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
      have hg₀ : ContDiff ℝ m g₀ := contDiff_const.prodMk contDiff_snd
      let F (i : ι) := ((φ ∘ P i) ∘ g) - ((φ ∘ P i) ∘ g₀)
      have Fs (i : ι) : ContDiff ℝ m (F i) := by
        have S : ContDiff ℝ m (P i) := (polySmooth i).of_le le_top
        have hS : ContDiff ℝ m (φ ∘ P i) := hφ.comp S
        exact (hS.comp (f := g) hg).sub (hS.comp (f := g₀) hg₀)
      have uniformAt (f : C × X → ℝ) (hf : Continuous f) (hf0 : ∀ x, f (c w,x) = 0) :
          ∀ᶠ n in atTop, ∀ x ∈ torusBox d, |f (c (v n),x)| ≤ η := by
        let B := torusBox d
        let g := fun (z : C) (x : B) => f (z,x.val)
        have hg : Continuous (Function.uncurry g) :=
          hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        filter_upwards [hc.eventually (uniformZero (B := B) isCompact_Icc g hg (c w)
          (fun x => hf0 _) η hη)] with n hn
        exact fun x hx => hn ⟨x,hx⟩
      have valBound (i : ι) := uniformAt (fun y => F i ((0,y.1),y.2))
        ((Fs i).continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
        (fun x => by simp only [Pi.sub_apply, Function.comp_apply, sub_self, F, g, g₀])
      let inc : C × X → Y := fun y => ((0,y.1),y.2)
      have hinc : Continuous inc :=
        (continuous_const.prodMk continuous_fst).prodMk continuous_snd
      have derBound (i : ι) (j : Fin d) := uniformAt
        (fun y => (D j)^[m] (fun x => F i ((0,y.1),x)) y.2)
        (show Continuous ((fun y : Y => (D j)^[m] (fun x => F i (y.1,x)) y.2) ∘ inc) from
          (continuousJet (Pi.single j 1) m (F i) (Fs i)).comp hinc)
        (fun x => by
          simp only [F,Pi.sub_apply,Function.comp_apply,g,g₀,sub_self]
          exact congrFun (jetsZero j m) x)
      obtain ⟨n,hn,hj⟩ := ((Filter.eventually_all.2 valBound).and
        (Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (derBound i)))).exists
      let e := A (v n) - A w
      have he (x i) : e x i = F i ((0,c (v n)),x) := by
        simp only [e,Pi.sub_apply,F,Function.comp_apply,g,g₀,P,φ,hev,poly_eq]
      apply (hbad n).not_gt
      apply lt_of_le_of_lt (energyBound e _ _ η hη.le _ _) hsize
      · intro i
        simpa only [e,Pi.sub_apply,hev] using (outputSmooth h (v n) i).sub (outputSmooth h w i)
      · intro i j x
        simp only [e,Pi.sub_apply,hev]
        rw [projPeriodic j x (v n) i,projPeriodic j x w i]
      · intro i x hx
        rw [he]
        exact hn i x hx
      · intro i j x hx
        simp only [he]
        exact hj i j x hx
    refine ⟨a,h,h*deriv σ a,hcA,fun v hv => ?_⟩
    let e : TorusFun d ι := fun x i => err h (c v) x i
    have he (x i) : e x i = fourierProj N v x i -
        (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a) := by simp only [poly_eq, e, err]
    have hefun : fourierProj N v - A v = e := by
      funext x i; rw [he,Pi.sub_apply,Pi.sub_apply,hev]
    rw [hefun]
    refine (energyBound e (fun i => ?_) (fun i j x => ?_) b hb.le (fun i x hx => ?_)
      (fun i j x hx => ?_)).trans hsmall
    · simpa only [show (fun x => e x i) = _ from funext (fun x => he x i)] using
        (projSmooth v i).sub (outputSmooth h v i)
    · simp only [he]
      rw [projPeriodic j x v i]
    · simpa only [hg i h hh.ne' (c v) x, e] using h0 i (c v) ⟨v,hv,rfl⟩ x hx
    · simpa only [hj j i h hh.ne' (c v) x, e] using hj' j i (c v) ⟨v,hv,rfl⟩ x hx
  compactProjection {d : ℕ} {ι : Type} [Fintype ι] (t : ℝ) (C : Set (TorusFun d ι))
        (hC : IsSobolevCompact t C) (r : ℝ) (hr : 0 < r) :
        (∀ N (v : TorusFun d ι), MemL2 (fourierProj N v)) ∧
        (∀ N, ∃ L : ℝ, 0 < L ∧ ∀ (v w : TorusFun d ι), MemL2 v → MemL2 w →
          sobolevNorm t (fourierProj N v - fourierProj N w) ≤ ENNReal.ofReal L * sobolevNorm 0 (v-w)) ∧
        (∀ v w : TorusFun d ι, MemL2 v → MemL2 w →
          sobolevNorm t v ^ 2 ≤ 2 * sobolevNorm t (v-w)^2 + 2 * sobolevNorm t w^2) ∧
        (∃ N₀, ∀ N ≥ N₀, ∀ v ∈ C, sobolevNorm t (v - fourierProj N v) < ENNReal.ofReal r) := by
    classical
    have exhaustive : Tendsto (freqBox d) atTop atTop := by
      apply tendsto_atTop.2
      intro S
      let M := ∑ k ∈ S, ∑ j, (k j).natAbs
      filter_upwards [eventually_ge_atTop M] with N hN
      intro k hk
      simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      have h1 := Finset.single_le_sum (f := fun i => (k i).natAbs)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun q : Fin d → ℤ => ∑ i, (q i).natAbs)
        (fun q _ => Nat.zero_le _) hk
      have hj := h1.trans (h2.trans hN)
      omega
    let energy (v : TorusFun d ι) (k : Fin d → ℤ) :=
      ENNReal.ofReal ((2 * Real.pi)^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^t)) *
        ∑ i, (‖fourierCoeff v k i‖₊ : ENNReal)^2
    have tail (v : TorusFun d ι) (hv : MemSobolev t v) :
        Tendsto (fun N : ℕ => ∑' k : {k // k ∉ freqBox d N}, energy v k) atTop (𝓝 0) := by
      apply (ENNReal.tendsto_tsum_compl_atTop_zero _).comp exhaustive
      intro htop
      have hh := hv.2
      change (∑' k, energy v k) ^ ((1 : ℝ)/2) < ⊤ at hh
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hh
      exact lt_irrefl _ hh
    let remEnergy (N : ℕ) (v : TorusFun d ι) :=
      ∑' k : {k // k ∉ freqBox d N}, energy v k
    have splitEnergy (v w : TorusFun d ι) (hv : MemL2 v) (hw : MemL2 w) (k) :
        energy v k ≤ 2 * energy (v-w) k + 2 * energy w k := by
      dsimp only [energy]
      rw [show ∀ a b c : ENNReal, 2*(a*b)+2*(a*c) = a*(2*b+2*c) by intros; ring]
      apply mul_le_mul_right
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [coeffSub v w hv hw]
      exact_mod_cast (show ‖fourierCoeff v k i‖ ^ 2 ≤
        2 * ‖fourierCoeff v k i - fourierCoeff w k i‖ ^ 2 + 2 * ‖fourierCoeff w k i‖ ^ 2 by
          have h := norm_add_le (fourierCoeff v k i - fourierCoeff w k i) (fourierCoeff w k i)
          rw [sub_add_cancel] at h
          have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
          nlinarith only [hh,sq_nonneg (‖fourierCoeff v k i - fourierCoeff w k i‖ - ‖fourierCoeff w k i‖)])
    have hsquare (v : TorusFun d ι) : sobolevNorm t v ^ 2 = ∑' k, energy v k := by
      exact halfSquare _
    have split (v w : TorusFun d ι) (hv : MemL2 v) (hw : MemL2 w) :
        sobolevNorm t v ^ 2 ≤ 2 * sobolevNorm t (v-w)^2 + 2 * sobolevNorm t w^2 := by
      simp only [hsquare, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum (splitEnergy v w hv hw)
    have uniformTail (e : ENNReal) (he : 0 < e) :
        ∃ N₀, ∀ N ≥ N₀, ∀ v ∈ C, remEnergy N v < e := by
      by_contra! h
      choose M hM u hu hbad using h
      have hMlim : Tendsto M atTop atTop := tendsto_atTop_mono hM tendsto_id
      obtain ⟨w, hw, φ, hφ, hlim⟩ := hC.2 u hu
      have hwt := (tail w (hC.1 w hw)).comp (hMlim.comp hφ.tendsto_atTop)
      have hsq := ENNReal.Tendsto.pow (n := 2) hlim
      simp only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), hsquare] at hsq
      have hboth := (ENNReal.Tendsto.const_mul (a := 2) hsq (by simp only [ne_eq, not_true_eq_false, ENNReal.ofNat_ne_top, not_false_eq_true, or_true])).add
        (ENNReal.Tendsto.const_mul (a := 2) hwt (by simp only [ne_eq, not_true_eq_false, ENNReal.ofNat_ne_top, not_false_eq_true, or_true]))
      have hsmall : ∀ᶠ n in atTop, 2 * (∑' k, energy (u (φ n) - w) k) +
          2 * remEnergy (M (φ n)) w < e := by
        apply (show Tendsto _ _ (𝓝 (0 : ENNReal)) from by simpa only [Function.comp_apply, mul_zero, add_zero] using hboth).eventually (gt_mem_nhds he)
      obtain ⟨n, hn⟩ := hsmall.exists
      apply (not_lt_of_ge (hbad (φ n)))
      refine lt_of_le_of_lt ?_ hn
      calc
        _ ≤ ∑' k : {k // k ∉ freqBox d (M (φ n))}, (2 * energy (u (φ n)-w) k + 2 * energy w k) :=
          ENNReal.tsum_le_tsum fun k => splitEnergy _ _ (hC.1 _ (hu _)).1 (hC.1 _ hw).1 k
        _ ≤ _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          exact add_le_add (mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
            (Subtype.val_injective : Function.Injective (Subtype.val : {k // k ∉ freqBox d (M (φ n))} → _))
            (energy (u (φ n) - w))) 2) le_rfl
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := Real.two_pi_pos
    have ortho (k l : Fin d → ℤ) : (((T^d)⁻¹ : ℝ) : ℂ) *
        (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
          if k = l then 1 else 0 := by
      letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
      have liftChar (j : Fin d → ℤ) (t : UnitAddTorus (Fin d)) :
          fourierChar j (AetherFourier.representative t) = UnitAddTorus.mFourier j t := by
        let x := (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val
        have hx : (fun i => (x i : UnitAddCircle)) = t :=
          (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
        exact (AetherFourier.char_scale j x).symm.trans (congrArg (UnitAddTorus.mFourier j) hx)
      rw [← AetherFourier.integral_transport (fun x => fourierChar k x * fourierChar (-l) x)]
      simp_rw [liftChar,UnitAddTorus.mFourier_neg]
      have H := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) l k
      rw [ContinuousMap.inner_toLp] at H
      simpa only [show (l = k) ↔ k = l from eq_comm] using H
    have charCont (k : Fin d → ℤ) : Continuous (fourierChar k) := (charSmooth _).continuous
    have negChar (k : Fin d → ℤ) (x) :
        starRingEnd ℂ (fourierChar k x) = fourierChar (-k) x := by
      unfold fourierChar pairing
      rw [← Complex.exp_conj]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, map_mul, map_sum, map_intCast,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    Complex.ofReal_neg]
    have negCoeff {ι : Type} (v : TorusFun d ι) (k) (i) :
        starRingEnd ℂ (fourierCoeff v k i) = fourierCoeff v (-k) i := by
      unfold fourierCoeff
      rw [map_mul, ← integral_conj]
      simp only [Complex.conj_ofReal, map_mul, negChar]
    have negBox (N : ℕ) (k : Fin d → ℤ) : -k ∈ freqBox d N ↔ k ∈ freqBox d N := by
      simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
      constructor <;> intro h j <;> specialize h j <;> omega
    have projExpansion {ι : Type} (v : TorusFun d ι) (N) (x) (i) :
        (fourierProj N v x i : ℂ) = ∑ k ∈ freqBox d N, fourierCoeff v k i * fourierChar k x := by
      let z := ∑ k ∈ freqBox d N, fourierCoeff v k i * fourierChar k x
      have hz : starRingEnd ℂ z = z := by
        dsimp only [z]
        simp only [map_sum, map_mul, negCoeff, negChar]
        exact Finset.sum_nbij' (fun k => -k) (fun k => -k)
          (fun k hk => (negBox N k).2 hk) (fun k hk => (negBox N k).2 hk)
          (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun _ _ => rfl)
      obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hz
      change (z.re : ℂ) = z
      simp only [hr, Complex.ofReal_re]
    have projCoeff {ι : Type} (v : TorusFun d ι) (N) (l) (i) :
        fourierCoeff (fourierProj N v) l i =
          if l ∈ freqBox d N then fourierCoeff v l i else 0 := by
      unfold fourierCoeff at ⊢
      simp_rw [projExpansion, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
        rw [Finset.mul_sum]
        change (∑ k ∈ freqBox d N, (((T^d)⁻¹ : ℝ) : ℂ) * (fourierCoeff v k i * _)) = _
        simp_rw [mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (fourierCoeff v _ i), ortho]
        simp only [fourierCoeff, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      · intro k _
        exact ((continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc)
    have projL2 (N) (v : TorusFun d ι) : MemL2 (fourierProj N v) := by
      intro i
      have hc : Continuous (fun x => fourierProj N v x i) := by
        unfold fourierProj
        exact Complex.continuous_re.comp (continuous_finsetSum _ fun k _ =>
          continuous_const.mul (charCont k))
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
        ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    have projectionError (N) (v : TorusFun d ι) (hv : MemL2 v) :
        sobolevNorm t (v - fourierProj N v) ^ 2 = remEnergy N v := by
      rw [hsquare]
      change _ = ∑' k : {k // k ∈ {k | k ∉ freqBox d N}}, energy v k
      rw [tsum_subtype]
      apply tsum_congr
      intro k
      by_cases hk : k ∈ freqBox d N <;>
        simp [energy, coeffSub _ _ hv (projL2 N v), projCoeff, hk, Set.indicator]
    have uniformProjection (r : ℝ) (hr : 0 < r) : ∃ N₀, ∀ N ≥ N₀, ∀ v ∈ C,
        sobolevNorm t (v - fourierProj N v) < ENNReal.ofReal r := by
      obtain ⟨N, hN⟩ := uniformTail ((ENNReal.ofReal r)^2) (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hr) _)
      refine ⟨N, fun L hL a ha => ?_⟩
      apply lt_of_not_ge
      intro h
      have hh := pow_le_pow_left' h 2
      rw [projectionError L _ (hC.1 a ha).1] at hh
      exact (hN L hL _ ha).not_ge hh
    refine ⟨projL2, ?_, split, uniformProjection r hr⟩
    intro N
    let q (k : Fin d → ℤ) := (∑ j, (k j : ℝ)^2)^t
    have hq k : 0 ≤ q k := Real.rpow_nonneg (by positivity) _
    let M := 1 + ∑ k ∈ freqBox d N, q k
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨M^((1:ℝ)/2), Real.rpow_pos_of_pos hM _, fun v w hv hw => ?_⟩
    unfold sobolevNorm
    rw [← ENNReal.ofReal_rpow_of_nonneg hM.le (by norm_num : 0 ≤ (1:ℝ)/2),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.tsum_mul_left]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply ENNReal.tsum_le_tsum
    intro k
    simp only [coeffSub _ _ (projL2 N v) (projL2 N w),projCoeff,coeffSub v w hv hw,Real.rpow_zero]
    by_cases hk : k ∈ freqBox d N
    · simp only [if_pos hk, ← mul_assoc]
      apply mul_le_mul_left
      rw [← ENNReal.ofReal_mul hM.le]
      apply ENNReal.ofReal_le_ofReal
      have he : 1 + q k ≤ M := add_le_add_right
        (Finset.single_le_sum (f := q) (fun j _ => hq j) hk) 1
      have hf := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2*Real.pi)^d/2)
      change (2*Real.pi)^d/2 * (1+q k) ≤ _
      nlinarith only [hf,mul_nonneg (by positivity : 0 ≤ (2*Real.pi)^d/2) hM.le]
    · simp only [hk, ↓reduceIte, sub_self, nnnorm_zero, ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, zero_le]
  assemble (build : ∀ (net : FNO d ιa ιu) (N : ℕ) (α β γ : ℝ),
        ∃ B : FNO d ιa ιu, ∀ a, MemL2 a → ∀ x i, B.eval σ a x i =
          (σ (α + β * fourierProj N (net.eval σ a) x i)-σ α)/γ)
      (smoothOn : ∀ (N : ℕ) (K : Set (TorusFun d ιu)), IsSobolevCompact 0 K →
        ∀ ε : ℝ, 0 < ε → ∃ α β γ : ℝ,
        let F := fun (v : TorusFun d ιu) x i => (σ (α+β*fourierProj N v x i)-σ α)/γ
        SobolevContinuous 0 s' F ∧ ∀ v ∈ K, sobolevNorm s' (fourierProj N v - F v) ≤ ENNReal.ofReal ε) :
      UniversalApproxFNO σ d ιa ιu s 0 → UniversalApproxFNO σ d ιa ιu s s' := by
    classical
    intro base G hG K hK ε hε
    have imageCompact {t : ℝ} (G : TorusFun d ιa → TorusFun d ιu) (hG : SobolevContinuous s t G) :
        IsSobolevCompact t (G '' K) := by
      constructor
      · rintro _ ⟨a, ha, rfl⟩
        exact hG.1 a (hK.1 a ha)
      · intro v hv
        choose u hu huv using hv
        obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.2 u hu
        refine ⟨G a, ⟨a, ha, rfl⟩, φ, hφ, ENNReal.tendsto_nhds_zero.mpr ?_⟩
        intro e he
        obtain ⟨r, hr, hre⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
        have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
        obtain ⟨δ, hδ, hcont⟩ := hG.2 a (hK.1 a ha) r hr'
        filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with n hn
        rw [← huv (φ n)]
        exact (hcont _ (hK.1 _ (hu _)) hn).le.trans (by simpa only [ENNReal.ofReal_coe_nnreal] using hre.le)
    have compare (v : TorusFun d ιu) :
        sobolevNorm 0 v ≤ (2 : ENNReal) ^ ((1 : ℝ) / 2) * sobolevNorm s' v := by
      unfold sobolevNorm
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.tsum_mul_left]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← mul_assoc]
      apply mul_le_mul_left
      have hpow : 0 ≤ (∑ j, (k j : ℝ)^2) ^ s' := Real.rpow_nonneg (by positivity) _
      have hvol : 0 ≤ (2 * Real.pi)^d / 2 := by positivity
      rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_zero]
      nlinarith only [mul_nonneg hvol hpow]
    have hfac : (2 : ENNReal) ^ ((1 : ℝ) / 2) ≤ 2 := by
      calc
        _ ≤ (2 : ENNReal) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := ENNReal.rpow_one _
    have cmp (v : TorusFun d ιu) : sobolevNorm 0 v ≤ 2 * sobolevNorm s' v :=
      (compare v).trans (mul_le_mul_left hfac _)
    have hG₀ : SobolevContinuous s 0 G := by
      constructor
      · intro a ha
        obtain ⟨hl, hn⟩ := hG.1 a ha
        exact ⟨hl, (cmp _).trans_lt (ENNReal.mul_lt_top (by norm_num) hn)⟩
      · intro a ha e he
        obtain ⟨δ, hp, hd⟩ := hG.2 a ha (e / 2) (by positivity)
        refine ⟨δ, hp, fun b hb hbδ => ?_⟩
        calc
          _ ≤ 2 * sobolevNorm s' (G b - G a) := cmp _
          _ < 2 * ENNReal.ofReal (e / 2) := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) (hd b hb hbδ)
          _ = _ := by rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    obtain ⟨projMem, invBound, split, N, hN⟩ :=
      compactProjection s' (G '' K) (imageCompact G hG) (ε/4) (by positivity)
    obtain ⟨L,hL,smooth⟩ := invBound N
    obtain ⟨net,hnet,herr⟩ := base G hG₀ K hK (ε/4/L) (by positivity)
    have cancel (r : ℝ) (hr : 0 ≤ r) :
        ENNReal.ofReal L * ENNReal.ofReal (r/L) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_mul hL.le]
      congr 1
      field_simp
    have projectedError (a) (ha : a ∈ K) :
        sobolevNorm s' (fourierProj N (G a) - fourierProj N (net.eval σ a)) ≤ ENNReal.ofReal (ε/4) := by
      exact (smooth _ _ (hG.1 a (hK.1 a ha)).1 (hnet.1 a (hK.1 a ha)).1).trans
        ((mul_le_mul_right (herr a ha) _).trans_eq (cancel _ (by positivity)))
    let H := fun a => fourierProj N (net.eval σ a)
    have rawCompact := imageCompact (net.eval σ) hnet
    obtain ⟨α,β,γ,hAmem,hAerr⟩  := smoothOn N _ rawCompact (ε/4) (by positivity)
  
    let A := fun (v : TorusFun d ιu) x i => (σ (α + β * fourierProj N v x i)-σ α)/γ
    have combinedError (a) (ha : a ∈ K) :
        sobolevNorm s' (G a - A (net.eval σ a)) ≤ ENNReal.ofReal ε := by
      let u := G a
      let v := fourierProj N u
      let w := H a
      let z := A (net.eval σ a)
      have hu : MemL2 u := (hG.1 a (hK.1 a ha)).1
      have hv : MemL2 v := projMem N u
      have hw : MemL2 w := projMem N _
      have hz : MemL2 z := (hAmem.1 _ (hnet.1 a (hK.1 a ha))).1
      have subL2 (f g : TorusFun d ιu) (hf : MemL2 f) (hg : MemL2 g) :
          MemL2 (f-g) := fun i => (hf i).sub (hg i)
      have first := split (u-z) (v-z) (subL2 _ _ hu hz) (subL2 _ _ hv hz)
      have second := split (v-z) (w-z) (subL2 _ _ hv hz) (subL2 _ _ hw hz)
      rw [show u-z-(v-z) = u-v from sub_sub_sub_cancel_right ..] at first
      rw [show v-z-(w-z) = v-w from sub_sub_sub_cancel_right ..] at second
      let q := ENNReal.ofReal (ε/4)
      have e1 : sobolevNorm s' (u-v) ≤ q := (hN N le_rfl u ⟨a,ha,rfl⟩).le
      have e2 : sobolevNorm s' (v-w) ≤ q := projectedError a ha
      have e3 : sobolevNorm s' (w-z) ≤ q := hAerr _ ⟨a,ha,rfl⟩
      have es : sobolevNorm s' (v-z)^2 ≤ 2*q^2 + 2*q^2 := second.trans (add_le_add (mul_le_mul_right (pow_le_pow_left' e2 2) 2)
        (mul_le_mul_right (pow_le_pow_left' e3 2) 2))
      have ef : sobolevNorm s' (u-z)^2 ≤ 2*q^2 + 2*(2*q^2 + 2*q^2) := first.trans (add_le_add (mul_le_mul_right (pow_le_pow_left' e1 2) 2) (mul_le_mul_right es 2))
      change sobolevNorm s' (u-z) ≤ _
      by_contra! bad
      have low := ENNReal.rpow_lt_rpow bad (by norm_num : (0:ℝ) < (2:ℕ))
      simp only [ENNReal.rpow_natCast] at low
      apply (low.trans_le ef).not_ge
      rw [show 2*q^2 + 2*(2*q^2+2*q^2) = 10*q^2 by ring]
      dsimp only [q]
      rw [← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_pow (by positivity : 0 ≤ ε/4)]
      rw [show (10:ENNReal) = ENNReal.ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [sq_nonneg ε]
  
    have compositeContinuous : SobolevContinuous s s' (fun a => A (net.eval σ a)) := by
      refine ⟨fun a ha => hAmem.1 _ (hnet.1 a ha), ?_⟩
      intro a ha r hr
      obtain ⟨e,he,hout⟩ := hAmem.2 _ (hnet.1 a ha) r hr
      obtain ⟨δ,hδ,hin⟩ := hnet.2 a ha e he
      exact ⟨δ,hδ,fun b hb hd => hout _ (hnet.1 b hb) (hin b hb hd)⟩
    obtain ⟨B,hB⟩ := build net N α β γ
    have eqv (a) (ha : MemSobolev s a) : B.eval σ a = A (net.eval σ a) :=
      funext fun x => funext fun i => hB a ha.1 x i
    refine ⟨B,⟨fun a ha => (eqv a ha) ▸ compositeContinuous.1 a ha, ?_⟩, ?_⟩
    · intro a ha z hz
      obtain ⟨δ,hδ,hc⟩ := compositeContinuous.2 a ha z hz
      exact ⟨δ,hδ,fun b hb hba => by rw [eqv a ha,eqv b hb]; exact hc b hb hba⟩
    · intro a ha
      rw [eqv a (hK.1 a ha)]
      exact combinedError a ha
  appendLayer (net : FNO d ιa ιu) (N : ℕ) (α β γ : ℝ) :
      ∃ B : FNO d ιa ιu, ∀ a, MemL2 a → ∀ x i, B.eval σ a x i =
        (σ (α + β * fourierProj N (net.eval σ a) x i) - σ α) / γ := by
    classical
    letI : IsFiniteMeasure (torusMeasure d) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    let n := Fintype.card ιu
    let e : ιu ≃ Fin n := Fintype.equivFin ιu
    let r := n+1
    let M := max net.modes N
    let crop {p : ℕ} (m : ℕ) (P : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) :=
      fun k => if k ∈ freqBox d m then P k else 0
    have cropEq {p : ℕ} (m : ℕ) (hm : m ≤ M) (P : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
        (v : TorusFun d (Fin p)) : fourierMultiplier M (crop m P) v = fourierMultiplier m P v := by
      have hsub : freqBox d m ⊆ freqBox d M := by
        intro k hk
        simp only [freqBox,Fintype.mem_piFinset,Finset.mem_Icc] at *
        intro j
        have := hk j
        omega
      funext x i
      unfold fourierMultiplier
      congr 1
      rw [← Finset.sum_subset hsub (f := fun k => ∑ j, crop m P k i j * fourierCoeff v k j * fourierChar k x)
        (fun k _ hk => by simp only [hk, ↓reduceIte, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, crop])]
      exact Finset.sum_congr rfl fun k hk => by simp only [hk, ↓reduceIte, crop]
    let pad {R : Type} [Zero R] (P : Matrix (Fin net.lift) (Fin net.lift) R) :
        Matrix (Fin (net.lift+r)) (Fin (net.lift+r)) R :=
      Fin.append (fun i => Fin.append (P i) 0) 0
    let mat (j : Fin r) : Fin net.lift → ℝ := Fin.cases 0 (fun l => net.Q (e.symm l)) j
    let lastP : (Fin d → ℤ) → Matrix (Fin (net.lift+r)) (Fin (net.lift+r)) ℂ :=
      fun _ => Fin.append 0 (fun j => Fin.append (fun t => (β : ℂ) * (mat j t : ℂ)) 0)
    let B : FNO d ιa ιu := {
      lift := net.lift+r, depth := net.depth+1, modes := M,
      R := Fin.append net.R 0,
      Q := fun i => Fin.append 0 (Fin.cases (-γ⁻¹) (fun l => if l = e i then γ⁻¹ else 0)),
      W := Fin.lastCases 0 (fun l => pad (net.W l)),
      P := Fin.lastCases (crop N lastP) (fun l k => pad (crop net.modes (net.P l) k)),
      b := Fin.lastCases (fun _ _ => α) (fun l x => Fin.append (net.b l x) 0),
      b_memL2 := by
        intro l
        refine Fin.lastCases ?_ (fun t => ?_) l
        · intro i
          simpa only [Fin.lastCases_last] using (memLp_const (μ := torusMeasure d) (p := 2) α)
        · intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa only [Fin.lastCases_castSucc, Fin.append_left] using net.b_memL2 t j
          · simpa using (MemLp.zero (ε := ℝ) (μ := torusMeasure d) (p := 2)) }
    let left (v : TorusFun d (Fin (net.lift+r))) : TorusFun d (Fin net.lift) :=
      fun x j => v x (Fin.castAdd r j)
    have cf (v : TorusFun d (Fin (net.lift+r))) (k) (j) :
        fourierCoeff v k (Fin.castAdd r j) = fourierCoeff (left v) k j := rfl
    have layerLeft (v : TorusFun d (Fin (net.lift+r))) (l : Fin net.depth) :
        left (B.layer σ l.castSucc v) = net.layer σ l (left v) := by
      funext x i
      have spec := congrFun (congrFun (cropEq net.modes (le_max_left _ _) (net.P l) (left v)) x) i
      have hW : B.W l.castSucc = pad (net.W l) := by
        dsimp only [B]
        rw [Fin.lastCases_castSucc]
      have hP : B.P l.castSucc = fun k => pad (crop net.modes (net.P l) k) := by
        dsimp only [B]
        rw [Fin.lastCases_castSucc]
      have hb : B.b l.castSucc = fun x => Fin.append (net.b l x) 0 := by
        dsimp only [B]
        rw [Fin.lastCases_castSucc]
      have prow {S : Type} [Zero S] (P : Matrix (Fin net.lift) (Fin net.lift) S) (i) :
          pad P (Fin.castAdd r i) = Fin.append (P i) 0 := Fin.append_left _ _ _
      have dotLeft {S : Type} [Semiring S] (g : Fin net.lift → S) (f : Fin (net.lift+r) → S) :
          (∑ j : Fin (net.lift+r), Fin.append g (0 : Fin r → S) j * f j) =
            ∑ j, g j * f (Fin.castAdd r j) := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left,Fin.append_right,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
      have weight : (B.W l.castSucc).mulVec (v x) (Fin.castAdd r i) =
          (net.W l).mulVec (left v x) i := by
        rw [hW]
        change (∑ j, pad (net.W l) (Fin.castAdd r i) j * v x j) = _
        rw [prow,dotLeft]
        rfl
      have blockSpec : fourierMultiplier M (B.P l.castSucc) v x (Fin.castAdd r i) =
          fourierMultiplier M (crop net.modes (net.P l)) (left v) x i := by
        rw [hP]
        unfold fourierMultiplier
        apply congrArg Complex.re
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        apply congrArg (· * fourierChar k x)
        change (∑ t, pad (crop net.modes (net.P l) k) (Fin.castAdd r i) t * fourierCoeff v k t) = _
        rw [prow]
        exact dotLeft (crop net.modes (net.P l) k i) (fourierCoeff v k)
      change σ (_ + _ + _) = _
      simp only [left,FNO.layer] at ⊢
      have hbval : B.b l.castSucc x (Fin.castAdd r i) = net.b l x i := by
        rw [hb]
        exact Fin.append_left _ _ _
      rw [weight,blockSpec,spec,hbval]
    obtain ⟨Lip,hlip⟩ := hσ.2.1
    have act (f : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (torusMeasure d)) :
        MemLp (fun x => σ (f x)) 2 (torusMeasure d) := by
      have hc : LipschitzWith Lip (fun t => σ t - σ 0) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using hlip.dist_le_mul x y
      have h := (hc.comp_memLp (sub_self _) hf).add (memLp_const (μ := torusMeasure d) (p := 2) (σ 0))
      convert h using 1
      funext x
      exact (sub_add_cancel _ _).symm
    have matL2 {I J : Type} [Fintype I] (P : Matrix J I ℝ) (v : TorusFun d I) (hv : MemL2 v) :
        MemL2 (fun x => P.mulVec (v x)) := by
      intro i
      exact memLp_finsetSum _ (fun j _ => (hv j).const_mul (P i j))
    have stepL2 (v : TorusFun d (Fin net.lift)) (hv : MemL2 v) (l : Fin net.depth) :
        MemL2 (net.layer σ l v) := by
      intro i
      apply act
      apply ((matL2 _ _ hv i).add (net.b_memL2 l i)).add
      have hc : Continuous (fun x => fourierMultiplier net.modes (net.P l) v x i) := by
        apply Complex.continuous_re.comp
        exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul (charSmooth k).continuous
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
        ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    refine ⟨B,fun a ha => ?_⟩
    let u := (List.finRange net.depth).foldl (fun v l => net.layer σ l v) (fun x => net.R.mulVec (a x))
    let v := (List.finRange net.depth).foldl (fun v (l : Fin net.depth) => B.layer σ l.castSucc v)
      (fun x => B.R.mulVec (a x))
    have foldL2 (ls : List (Fin net.depth)) (w) (hw : MemL2 w) :
        MemL2 (ls.foldl (fun w l => net.layer σ l w) w) := by
      induction ls generalizing w with
      | nil => exact hw
      | cons l ls ih => exact ih _ (stepL2 w hw l)
    have hu : MemL2 u := foldL2 _ _ (matL2 _ a ha)
    have foldLeft (ls : List (Fin net.depth)) (w) :
        left (ls.foldl (fun w (l : Fin net.depth) => B.layer σ l.castSucc w) w) =
          ls.foldl (fun w l => net.layer σ l w) (left w) := by
      induction ls generalizing w with
      | nil => rfl
      | cons l ls ih => simp only [List.foldl_cons,ih,layerLeft]
    have hv : left v = u := by
      unfold v u
      rw [foldLeft]
      congr 1
      funext x j
      change (∑ i, B.R (Fin.castAdd r j) i * a x i) = _
      rw [show B.R (Fin.castAdd r j) = net.R j from Fin.append_left _ _ _]
      rfl
    have readout (x) (i) : net.eval σ a x i = net.Q.mulVec (u x) i := rfl
    have cfQ (k : Fin d → ℤ) (i : ιu) : fourierCoeff (net.eval σ a) k i =
        ∑ j, (net.Q i j : ℂ) * fourierCoeff u k j := by
      simp only [fourierCoeff,readout,Matrix.mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,
        Finset.sum_mul,mul_assoc]
      rw [integral_finsetSum _ (fun j _ => (coeffInt u hu k j).const_mul (net.Q i j : ℂ))]
      simp only [integral_const_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have finSpec (x) (j : Fin r) : fourierMultiplier M (crop N lastP) v x (Fin.natAdd net.lift j) =
        (∑ k ∈ freqBox d N, ∑ t, ((β : ℂ)*(mat j t : ℂ))*fourierCoeff u k t * fourierChar k x).re := by
      rw [cropEq N (le_max_right _ _)]
      simp only [fourierMultiplier,lastP,Fin.append_right,Fin.sum_univ_add,Fin.append_left,
        cf,hv,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    let w := B.layer σ (Fin.last net.depth) v
    have lastEval (x) (j : Fin r) : w x (Fin.natAdd net.lift j) =
        σ (α + (∑ k ∈ freqBox d N, ∑ t, ((β : ℂ)*(mat j t : ℂ))*fourierCoeff u k t * fourierChar k x).re) := by
      change σ (_ + _ + _) = _
      simp only [B,Fin.lastCases_last,Matrix.zero_mulVec,Pi.zero_apply,zero_add,finSpec]
    have baseline (x) : w x (Fin.natAdd net.lift (0 : Fin r)) = σ α := by
      simp only [lastEval, Fin.cases_zero, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul,
    Finset.sum_const_zero, Complex.zero_re, add_zero, mat]
    have channel (x) (i : ιu) : w x (Fin.natAdd net.lift (e i).succ) =
        σ (α + β * fourierProj N (net.eval σ a) x i) := by
      rw [lastEval]
      unfold fourierProj
      simp only [mat,Fin.cases_succ,Equiv.symm_apply_apply,cfQ,Finset.sum_mul]
      rw [← Complex.re_ofReal_mul]
      simp only [Finset.mul_sum,mul_assoc]
    intro x i
    have unfoldEval : B.eval σ a x i = B.Q.mulVec (w x) i := by
      change B.Q.mulVec (((List.finRange (net.depth+1)).foldl (fun v l => B.layer σ l v)
        (fun x => B.R.mulVec (a x))) x) i = _
      rw [List.finRange_succ_last,List.foldl_append,List.foldl_map]
      rfl
    rw [unfoldEval]
    change (∑ j, Fin.append (0 : Fin net.lift → ℝ) (Fin.cases (-γ⁻¹)
      (fun l : Fin n => if l = e i then γ⁻¹ else 0)) j * w x j) = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,Fin.append_right]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,baseline,channel,div_eq_mul_inv]
    ring

  regularity {d : ℕ} {ι : Type} [Fintype ι] (s' : ℝ) (hs' : 0 ≤ s') (m : ℕ) (hm : s' < m) :
      let T := 2 * Real.pi
      let D := fun (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) => fderiv ℝ f x (Pi.single j 1)
      let U := (d : ℝ)^((m : ℝ)-1)
      let V := T^d/2
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) → MemSobolev s' v) ∧
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) →
        ∀ b : ℝ, 0 ≤ b → (∀ i x, x ∈ torusBox d → |v x i| ≤ b) →
        (∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) →
        sobolevNorm s' v ≤ (ENNReal.ofReal (V*(Fintype.card ι:ℝ)*(2+U*d)*b^2))^((1:ℝ)/2)) := by
    classical
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := Real.two_pi_pos
    have periodicIntegral {p : ℕ} (j : Fin (p+1))
        (f : (Fin (p+1) → ℝ) → ℂ) (hf : ContDiff ℝ 1 f)
        (hface : ∀ y, f (j.insertNth T y) = f (j.insertNth 0 y)) :
        (∫ x in torusBox (p+1), fderiv ℝ f x (Pi.single j 1)) = 0 := by
      let F (i : Fin (p+1)) := if i = j then f else fun _ => (0 : ℂ)
      let D (i : Fin (p+1)) (x : Fin (p+1) → ℝ) :=
        if i = j then fderiv ℝ f x else 0
      have hc (i) : Continuous (F i) := by
        by_cases hi : i = j
        · simpa only [F, if_pos hi] using hf.continuous
        · simpa only [F, if_neg hi] using (continuous_const (y := (0 : ℂ)) : Continuous (fun _ : Fin (p+1) → ℝ => (0 : ℂ)))
      have hd' (i x) : HasFDerivAt (F i) (D i x) x := by
        by_cases hi : i = j
        · simpa only [F,D,hi, ↓reduceIte] using (hf.differentiable (by simp only [ne_eq, one_ne_zero, not_false_eq_true]) x).hasFDerivAt
        · simpa only [F,D,if_neg hi] using (hasFDerivAt_const (0 : ℂ) x (𝕜 := ℝ))
      have hs (x) : (∑ i, D i x (Pi.single i 1)) = fderiv ℝ f x (Pi.single j 1) := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, D]
        · intro i _ hij
          simp only [hij, ↓reduceIte, zero_apply, D]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      have H := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
        (0 : Fin (p+1) → ℝ) (fun _ => T) (fun _ => hT.le) F D ∅
        Set.countable_empty (fun i => (hc i).continuousOn) (fun x _ i => hd' i x)
        (by simp_rw [hs]; exact ((hf.continuous_fderiv (by simp only [ne_eq, one_ne_zero, not_false_eq_true])).clm_apply
              continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
      simp_rw [hs] at H
      refine H.trans (Finset.sum_eq_zero fun i _ => ?_)
      by_cases hi : i = j
      · subst i
        simp only [Pi.zero_comp, ↓reduceIte, hface, Pi.zero_apply, sub_self, F]
      · simp only [Pi.zero_comp, hi, ↓reduceIte, integral_zero, Pi.zero_apply, sub_self, F]
    have weightBound (k : Fin d → ℤ) :
        1 + (∑ j, (k j : ℝ)^2)^s' ≤
          2 + (d : ℝ)^((m : ℝ)-1) * ∑ j, ((k j : ℝ)^2)^m := by
      let q (j : Fin d) := (k j : ℝ)^2
      have hq (j) : 0 ≤ q j := sq_nonneg _
      have h1 : 1 ≤ (m : ℝ) := by
        exact_mod_cast (show 1 ≤ m by
          by_contra! H
          have : m = 0 := by omega
          simp only [this, CharP.cast_eq_zero] at hm
          linarith)
      have hpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := q) h1
        (fun j _ => hq j)
      simp only [Finset.card_univ,Fintype.card_fin,Real.rpow_natCast] at hpow
      change 1 + (∑ j, q j)^s' ≤ 2 + _
      by_cases hsum : 1 ≤ ∑ j, q j
      · have h := Real.rpow_le_rpow_of_exponent_le hsum hm.le
        rw [Real.rpow_natCast] at h
        exact add_le_add (by norm_num) (h.trans hpow)
      · have h := Real.rpow_le_one (Finset.sum_nonneg fun j _ => hq j) (le_of_not_ge hsum) hs'
        have hn : 0 ≤ (d : ℝ)^((m : ℝ)-1) * ∑ j, ((k j : ℝ)^2)^m := by positivity
        linarith only [h,hn]
    have parsevalContinuous (v : TorusFun d ι) (i : ι) (hv : Continuous (fun x => v x i)) :
        HasSum (fun k => ‖fourierCoeff v k i‖ ^ 2)
          ((T^d)⁻¹ * ∫ x in torusBox d, (v x i)^2) := by
      let w : TorusFun d ι := fun x _ => v x i
      have hw : MemL2 w := fun _ => (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).2
        ((hv.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      exact AetherFourier.box_parseval w hw i
    have charFace {p : ℕ} (j : Fin (p+1)) (k : Fin (p+1) → ℤ) (y : Fin p → ℝ) :
        fourierChar k (j.insertNth T y) = fourierChar k (j.insertNth 0 y) := by
      unfold fourierChar pairing
      rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove (fun i => (k i : ℝ) * j.insertNth (α := fun _ => ℝ) 0 y i) j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add,
        Complex.ofReal_add,add_mul,Complex.exp_add]
      have h : (((k j : ℝ) * T : ℝ) : ℂ) * Complex.I = k j * (2 * Real.pi * Complex.I) := by
        dsimp [T]; push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have charDeriv {p : ℕ} (k : Fin p → ℤ) (j : Fin p) (x : Fin p → ℝ) :
        fderiv ℝ (fourierChar k) x (Pi.single j 1) =
          fourierChar k x * (k j : ℂ) * Complex.I := by
      let L : (Fin p → ℝ) →L[ℝ] ℝ := ∑ i, (k i : ℝ) • ContinuousLinearMap.proj i
      have hL (z) : L z = pairing k z := by simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, pairing, L]
      have h := ((Complex.ofRealCLM.hasFDerivAt.comp x L.hasFDerivAt).mul_const Complex.I)
      have h' := ((Complex.hasDerivAt_exp ((L x : ℂ)*Complex.I)).hasFDerivAt.restrictScalars ℝ).comp x h
      have E : fourierChar k = fun z => Complex.exp ((L z : ℂ) * Complex.I) := by
        funext z; rw [hL]; rfl
      rw [E]
      refine (congrArg (fun l : (Fin p → ℝ) →L[ℝ] ℂ => l (Pi.single j 1)) h'.fderiv).trans ?_
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast, ContinuousLinearMap.comp_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofRealCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, L]
      <;> ring
    have coeffDiff {p : ℕ} (j : Fin (p+1)) (k : Fin (p+1) → ℤ)
        (f : (Fin (p+1) → ℝ) → ℂ) (hf : ContDiff ℝ 1 f)
        (hface : ∀ y, f (j.insertNth T y) = f (j.insertNth 0 y)) :
        (∫ x in torusBox (p+1), fderiv ℝ f x (Pi.single j 1) * fourierChar (-k) x) =
          ((k j : ℂ) * Complex.I) * ∫ x in torusBox (p+1), f x * fourierChar (-k) x := by
      let e := fourierChar (-k)
      have he' : ContDiff ℝ 1 e := (charSmooth (-k)).of_le le_top
      have hp := periodicIntegral j (fun x => f x * e x) (hf.mul he') (fun y => by
        rw [hface y, show e (j.insertNth T y) = e (j.insertNth 0 y) from charFace j (-k) y])
      have heD (x) := charDeriv (-k) j x
      let c := (k j : ℂ) * Complex.I
      have hprod (x) : fderiv ℝ (fun y => f y * e y) x (Pi.single j 1) =
          fderiv ℝ f x (Pi.single j 1) * e x - c * (f x * e x) := by
        rw [fderiv_fun_mul (hf.differentiable (by simp only [ne_eq, one_ne_zero, not_false_eq_true]) x) (he'.differentiable (by simp only [ne_eq, one_ne_zero, not_false_eq_true]) x)]
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
        change f x * fderiv ℝ (fourierChar (-k)) x _ + _ = _
        rw [heD]
        simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, e, c]
        ring
      have hA : Continuous (fun x => fderiv ℝ f x (Pi.single j 1) * e x) :=
        ((hf.continuous_fderiv (by simp only [ne_eq, one_ne_zero, not_false_eq_true])).clm_apply continuous_const).mul he'.continuous
      have hB : Continuous (fun x => c * (f x * e x)) :=
        continuous_const.mul (hf.continuous.mul he'.continuous)
      simp_rw [hprod] at hp
      unfold torusBox at hp
      rw [integral_sub (hA.continuousOn.integrableOn_compact isCompact_Icc)
        (hB.continuousOn.integrableOn_compact isCompact_Icc), integral_const_mul] at hp
      exact sub_eq_zero.mp hp
    let D {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :=
      fderiv ℝ f x (Pi.single j 1)
    have iterCoeff {p : ℕ} (j : Fin (p+1)) (r : ℕ)
        (f : (Fin (p+1) → ℝ) → ℝ) (hf : ContDiff ℝ r f)
        (hper : ∀ x, f (x + Pi.single j T) = f x) :
        let g := (D j)^[r] f
        Continuous g ∧ ∀ k : Fin (p+1) → ℤ,
          (∫ x in torusBox (p+1), (g x : ℂ) * fourierChar (-k) x) =
            ((k j : ℂ) * Complex.I)^r *
              ∫ x in torusBox (p+1), (f x : ℂ) * fourierChar (-k) x := by
      induction r generalizing f with
      | zero => exact ⟨hf.continuous,fun k => by simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]⟩
      | succ r ih =>
        let u : Fin (p+1) → ℝ := Pi.single j 1
        let Df := fun x => fderiv ℝ f x u
        have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
        have hs : ContDiff ℝ r Df :=
          (hf.fderiv_right (by simp only [Nat.cast_add, Nat.cast_one, Std.le_refl])).clm_apply contDiff_const
        have hD (x) : Df (x + Pi.single j T) = Df x := by
          unfold Df
          rw [← fderiv_comp_add_right, show (fun x => f (x + Pi.single j T)) = f from funext hper]
        obtain ⟨hg,hgk⟩ := ih Df hs hD
        simp only [Function.iterate_succ_apply]
        refine ⟨hg,fun k => ?_⟩
        change (∫ x in torusBox (p+1), (((D j)^[r] Df x : ℝ) : ℂ) * _) = _
        have hfce (y : Fin p → ℝ) :
            f (j.insertNth T y) = f (j.insertNth 0 y) := by
          convert hper (j.insertNth 0 y) using 2
          apply funext
          rw [Fin.forall_iff_succAbove j]
          simp only [Fin.insertNth_apply_same, Pi.add_apply, Pi.single_eq_same, zero_add, Fin.insertNth_apply_succAbove,
    ne_eq, Fin.succAbove_ne, not_false_eq_true, Pi.single_eq_of_ne, add_zero, implies_true, and_self]
        have h := coeffDiff j k (fun x => (f x : ℂ)) (Complex.ofRealCLM.contDiff.comp h1)
          (fun y => congrArg Complex.ofReal (hfce y))
        have hd (x) : fderiv ℝ (fun z => (f z : ℂ)) x u = (Df x : ℂ) := by
          exact congrArg (fun L : (Fin (p+1) → ℝ) →L[ℝ] ℂ => L u)
            ((Complex.ofRealCLM.hasFDerivAt.comp x (h1.differentiable (by simp only [ne_eq, one_ne_zero, not_false_eq_true]) x).hasFDerivAt).fderiv)
        change (∫ x in torusBox (p+1), fderiv ℝ (fun z => (f z : ℂ)) x u * _) = _ at h
        simp_rw [hd] at h
        rw [hgk, h, pow_succ]; ring
    have hstep {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (hf : ContDiff ℝ m f)
        (hper : ∀ x, f (x + Pi.single j T) = f x) :
        let g := (D j)^[m] f
        Continuous g ∧ ∀ k : Fin p → ℤ,
          (∫ x in torusBox p, (g x : ℂ) * fourierChar (-k) x) =
            ((k j : ℂ) * Complex.I)^m *
              ∫ x in torusBox p, (f x : ℂ) * fourierChar (-k) x := by
      cases p with
      | zero => exact Fin.elim0 j
      | succ p => exact iterCoeff j m f hf hper
    have directionSum (v : TorusFun d ι) (i : ι) (j : Fin d) (hv : ContDiff ℝ m (fun x => v x i))
        (hp : ∀ j x, v (x + Pi.single j T) i = v x i) :
        HasSum (fun k : Fin d → ℤ => ((k j : ℝ)^2)^m * ‖fourierCoeff v k i‖^2)
          ((T^d)⁻¹ * ∫ x in torusBox d, ((D j)^[m] (fun x => v x i) x)^2) := by
      let g := (D j)^[m] (fun x => v x i)
      obtain ⟨hg,hkg⟩ := hstep j _ hv (hp j)
      let w : TorusFun d ι := fun x _ => g x
      have hc (k) : fourierCoeff w k i = ((k j : ℂ)*Complex.I)^m * fourierCoeff v k i := by
        unfold fourierCoeff
        change _ * (∫ x in torusBox d, (((D j)^[m] (fun x => v x i) x : ℝ) : ℂ) * _) = _
        rw [hkg]
        ring
      apply (parsevalContinuous w i hg).congr_fun
      intro k
      rw [hc]
      have hsq (t : ℝ) : (|t|^m)^2 = (t^2)^m := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
      simp only [mul_pow, Complex.norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_I, one_pow, mul_one, hsq]
    have smoothSummable (v : TorusFun d ι) (i : ι) (hv : ContDiff ℝ m (fun x => v x i))
        (hp : ∀ j x, v (x + Pi.single j T) i = v x i) :
        Summable (fun k => (1 + (∑ j, (k j : ℝ)^2)^s') * ‖fourierCoeff v k i‖^2) := by
      let A (k : Fin d → ℤ) := ‖fourierCoeff v k i‖^2
      have h0 : Summable A := (parsevalContinuous v i hv.continuous).summable
      have hj (j : Fin d) : Summable (fun k : Fin d → ℤ => ((k j : ℝ)^2)^m * A k) :=
        (directionSum v i j hv hp).summable
      apply Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_right (weightBound k) (sq_nonneg _))
      have hfin := summable_sum (s := Finset.univ) (fun j _ => hj j)
      apply ((h0.mul_left 2).add (hfin.mul_left ((d : ℝ)^((m : ℝ)-1)))).congr
      intro k
      rw [← Finset.sum_mul]
      dsimp [A]
      ring
    let U := (d : ℝ)^((m : ℝ)-1)
    let V := T^d / 2
    have hu : 0 ≤ U := by dsimp [U]; positivity
    have hv0 : 0 ≤ V := by dsimp [V]; positivity
    have vol : (volume (torusBox d)).toReal = T^d := by
      simp only [torusBox,
    Real.volume_Icc_pi_toReal (show (0 : Fin d → ℝ) ≤ (fun _ => 2 * Real.pi) from fun _ => Real.two_pi_pos.le),
    Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, T]
    let A (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) := ‖fourierCoeff v k i‖^2
    let W (k : Fin d → ℤ) := 1 + (∑ j, (k j : ℝ)^2)^s'
    have normEq (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i) :
        sobolevNorm s' v = ENNReal.ofReal (V * ∑ i, ∑' k, W k * A v k i)^((1:ℝ)/2) := by
      have Ss (i : ι) : Summable (fun k => W k * A v k i) := smoothSummable v i (hv i) (hp i)
      have SS := hasSum_sum (s := Finset.univ) (fun i _ => (Ss i).hasSum)
      have SV := SS.mul_left V
      unfold sobolevNorm
      congr 1
      calc
        _ = ∑' k, ENNReal.ofReal (V * ∑ i, W k * A v k i) := by
          congr 1; funext k
          rw [← Finset.mul_sum, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hv0 (by dsimp [W]; positivity)),
            ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
          simp only [A, ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]; rfl
        _ = ENNReal.ofReal (V * ∑ i, ∑' k, W k * A v k i) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by dsimp [W,A]; positivity) SV.summable,SV.tsum_eq]
    have smoothMem (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i) : MemSobolev s' v := by
      constructor
      · intro i
        have hc := (hv i).continuous
        exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
          ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      rw [normEq v hv hp]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have energyBound (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i)
        (b : ℝ) (hb : 0 ≤ b)
        (h0 : ∀ i x, x ∈ torusBox d → |v x i| ≤ b)
        (hm' : ∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) :
        sobolevNorm s' v ≤
          (ENNReal.ofReal (V * (Fintype.card ι : ℝ) * (2 + U*d) * b^2)) ^ ((1 : ℝ)/2) := by
      have H (f : (Fin d → ℝ) → ℝ) (hb' : ∀ x ∈ torusBox d, |f x| ≤ b) :
          (T^d)⁻¹ * (∫ x in torusBox d, (f x)^2) ≤ b^2 := by
        letI : IsFiniteMeasure (torusMeasure d) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
        have bound : (∫ x in torusBox d, (f x)^2) ≤ ∫ _ in torusBox d, b^2 := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
          filter_upwards [ae_restrict_mem (μ := volume) (s := torusBox d) measurableSet_Icc] with x hx
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb' x hx) 2
        calc
          _ ≤ _ := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr (pow_nonneg hT.le _))
          _ = b^2 := by rw [setIntegral_const,Measure.real,vol,smul_eq_mul,inv_mul_cancel_left₀ (pow_ne_zero d hT.ne')]
      have hi (i : ι) : (∑' k, W k * A v k i) ≤ (2 + U*d)*b^2 := by
        have S := parsevalContinuous v i (hv i).continuous
        have M (j : Fin d) := directionSum v i j (hv i) (hp i)
        have F := hasSum_sum (s := Finset.univ) (fun j _ => M j)
        have B := (S.mul_left 2).add (F.mul_left U)
        refine (hasSum_le (fun k => ?_) (smoothSummable v i (hv i) (hp i)).hasSum B).trans ?_
        · rw [← Finset.sum_mul]
          calc
            _ ≤ (2 + U * ∑ j, ((k j : ℝ)^2)^m) * ‖fourierCoeff v k i‖^2 :=
              mul_le_mul_of_nonneg_right (weightBound k) (sq_nonneg _)
            _ = _ := by ring
        · have hzero := H _ (h0 i)
          have hfin := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => H _ (hm' i j))
          simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hfin
          nlinarith only [hzero,mul_le_mul_of_nonneg_left hfin hu]
      rw [normEq v hv hp]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply ENNReal.ofReal_le_ofReal
      have hf := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hi i)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hf
      exact (mul_le_mul_of_nonneg_left hf hv0).trans_eq (by ring)
    exact ⟨smoothMem,energyBound⟩

end FourierNeuralOperator
end
end

open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem _root_.solution {d : ℕ} {ιa ιu : Type} [Fintype ιa] [Fintype ιu]
    (σ : ℝ → ℝ) (hσ : IsActivation σ) (s s' : ℝ) (hs : (d : ℝ) / 2 < s) (hs' : 0 ≤ s')
    (m : ℕ) (hm₁ : s' < m) (hm₂ : (d : ℝ) / 2 < m) (hσm : ContDiff ℝ m σ)
    (G : TorusFun d ιa → TorusFun d ιu) (hG : SobolevContinuous s s' G)
    (K : Set (TorusFun d ιa)) (hK : IsSobolevCompact s K)
    (hKc : ∀ a ∈ K, ContinuousOn a (torusBox d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ Np : PsiFNO d ιa ιu, ∀ a ∈ K, sobolevNorm s' (G a - Np.eval σ a) ≤ ENNReal.ofReal ε := by
  classical
  have imageCompact : IsSobolevCompact s' (G '' K) := by
    constructor
    · rintro _ ⟨a, ha, rfl⟩
      exact hG.1 a (hK.1 a ha)
    · intro v hv
      choose u hu huv using hv
      obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.2 u hu
      refine ⟨G a, ⟨a, ha, rfl⟩, φ, hφ, ENNReal.tendsto_nhds_zero.mpr ?_⟩
      intro e he
      obtain ⟨r, hr, hre⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
      have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
      obtain ⟨δ, hδ, hcont⟩ := hG.2 a (hK.1 a ha) r hr'
      filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with n hn
      rw [← huv (φ n)]
      exact (hcont _ (hK.1 _ (hu _)) hn).le.trans (by simpa using hre.le)
  let T : ℝ := 2*Real.pi
  obtain ⟨_,_,ortho,charCont,_,_⟩ := gridTools d
  change ∀ k l : Fin d → ℤ, (((T^d)⁻¹ : ℝ) : ℂ) * (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) = if k = l then 1 else 0 at ortho
  have interpExpansion {I : Type} (v : TorusFun d I) (N : ℕ) (x) (i) :
      (interp N v x i : ℂ) = ∑ k ∈ freqBox d N, dft N v k i * fourierChar k x :=
    interpFormula v N x i
  have interpCoeff {ι : Type} (v : TorusFun d ι) (N) (l) (i) :
      fourierCoeff (interp N v) l i =
        if l ∈ freqBox d N then dft N v l i else 0 := by
    unfold fourierCoeff at ⊢
    simp_rw [interpExpansion, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      rw [Finset.mul_sum]
      change (∑ k ∈ freqBox d N, (((T^d)⁻¹ : ℝ) : ℂ) * (dft N v k i * _)) = _
      simp_rw [mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (dft N v _ i), ortho]
      simp [mul_ite, fourierCoeff, dft]
    · intro k _
      exact ((continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc)
  have gridErrorNorm (N : ℕ) (v : TorusFun d ιu) :
      sobolevNorm s' (interp N v) =
        (∑ k ∈ freqBox d N,
          ENNReal.ofReal ((2 * Real.pi)^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^s')) *
            ∑ i, (‖dft N v k i‖₊ : ENNReal)^2)^((1 : ℝ)/2) := by
    unfold sobolevNorm
    congr 1
    rw [tsum_eq_sum (s := freqBox d N) (fun k hk => by simp [interpCoeff, hk])]
    exact Finset.sum_congr rfl (fun k hk => by simp [interpCoeff, hk])
  have gridStability (N : ℕ) (v : ℕ → TorusFun d ιu)
      (hv : ∀ j i, Tendsto (fun n => v n (gridPoint N j) i) atTop (𝓝 0)) :
      Tendsto (fun n => sobolevNorm s' (interp N (v n))) atTop (𝓝 0) := by
    have hd (k : Fin d → ℤ) (i : ιu) :
        Tendsto (fun n => dft N (v n) k i) atTop (𝓝 0) := by
      have hj (j : Fin d → Fin (2*N+1)) :
          Tendsto (fun n => (v n (gridPoint N j) i : ℂ) * fourierChar (-k) (gridPoint N j))
            atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hv j i)).mul_const
          (fourierChar (-k) (gridPoint N j)))
      simpa [dft] using (tendsto_finsetSum Finset.univ (fun j _ => hj j)).const_mul
        (((((2*N+1 : ℝ)^d)⁻¹ : ℝ) : ℂ))
    let weight (k : Fin d → ℤ) := ENNReal.ofReal
      ((2 * Real.pi)^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^s'))
    have hi (k : Fin d → ℤ) (i : ιu) :
        Tendsto (fun n => (‖dft N (v n) k i‖₊ : ENNReal)^2) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_coe.continuousAt.tendsto.comp ((hd k i).nnnorm.pow 2)
    have hk (k : Fin d → ℤ) :
        Tendsto (fun n => weight k * ∑ i, (‖dft N (v n) k i‖₊ : ENNReal)^2) atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum Finset.univ (fun i _ => hi k i)
      simpa using ENNReal.Tendsto.const_mul (a := weight k) hsum (Or.inr ENNReal.ofReal_ne_top)
    simp_rw [gridErrorNorm]
    simpa [weight, Function.comp_def] using (ENNReal.continuous_rpow_const (y := (1:ℝ)/2)).continuousAt.tendsto.comp
      (tendsto_finsetSum (freqBox d N) (fun k _ => hk k))

  have gridTolerance (N : ℕ) (η : ℝ) (hη : 0 < η) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ v : TorusFun d ιu,
        (∀ j i, |v (gridPoint N j) i| ≤ δ) →
        sobolevNorm s' (interp N v) < ENNReal.ofReal η := by
    by_contra! h
    obtain ⟨δ, hδanti, hδpos, hδlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose v hv hbad using fun n => h (δ n) (hδpos n)
    have hnodes j i : Tendsto (fun n => v n (gridPoint N j) i) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun n => v n (gridPoint N j) i)
        (show Tendsto (fun n => -δ n) atTop (𝓝 0) by simpa using hδlim.neg) hδlim
      · exact fun n => (abs_le.mp (hv n j i)).1
      · exact fun n => (abs_le.mp (hv n j i)).2
    obtain ⟨n, hn⟩ := ((gridStability N v hnodes).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
    exact (not_lt_of_ge (hbad n)) hn
  have interpSub (N : ℕ) (v w : TorusFun d ιu) :
      interp N (v-w) = interp N v - interp N w := by
    funext x i
    have hdft (k : Fin d → ℤ) :
        dft N (v-w) k i = dft N v k i - dft N w k i := by
      simp only [dft, Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]
    simp only [interp, hdft, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]
  have gridApprox (N : ℕ) (η : ℝ) (hη : 0 < η) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ p v : TorusFun d ιu, interp N p = p →
        (∀ j i, |p (gridPoint N j) i - v (gridPoint N j) i| ≤ δ) →
        sobolevNorm s' (p - interp N v) < ENNReal.ofReal η := by
    obtain ⟨δ, hδ, h⟩ := gridTolerance N η hη
    refine ⟨δ, hδ, fun p v hp hv => ?_⟩
    simpa only [interpSub, hp] using h (p-v) hv
  have combine {I : Type} [Fintype I] (t : ℝ) (v w : TorusFun d I)
      (hv : MemL2 v) (hw : MemL2 w) (r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q)
      (hd : sobolevNorm t (v-w) ≤ ENNReal.ofReal r) (hn : sobolevNorm t w ≤ ENNReal.ofReal q) :
      sobolevNorm t v ≤ ENNReal.ofReal (2*(r+q)) := by
    have hempty : IsSobolevCompact t (∅ : Set (TorusFun d I)) :=
      ⟨fun a h => h.elim, fun u hu => (hu 0).elim⟩
    have hsplit := (FourierNeuralOperator.certifiedReduction.compactProjection t _ hempty 1 zero_lt_one).2.2.1 v w hv hw
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < (2:ℕ))).mp
    simp only [ENNReal.rpow_natCast]
    apply hsplit.trans
    apply (add_le_add (mul_le_mul_right (pow_le_pow_left' hd 2) 2)
      (mul_le_mul_right (pow_le_pow_left' hn 2) 2)).trans
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*(r+q)),
      show (2:ENNReal) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg r, sq_nonneg q, mul_nonneg hr hq])
  have compactBound {I : Type} [Fintype I] (t : ℝ) (S : Set (TorusFun d I)) (hS : IsSobolevCompact t S) :
      ∃ R : ℝ, 0 < R ∧ ∀ a ∈ S, sobolevNorm t a ≤ ENNReal.ofReal R := by
    by_contra! bad
    choose u hu hnorm using fun n : ℕ => bad ((n:ℝ)+1) (by positivity)
    obtain ⟨a,ha,φ,hφ,hlim⟩ := hS.2 u hu
    let R := (sobolevNorm t a).toReal
    have hR : sobolevNorm t a ≤ ENNReal.ofReal R := (ENNReal.ofReal_toReal (hS.1 a ha).2.ne).ge
    obtain ⟨n, hn⟩ := exists_nat_gt (2*(1+R))
    obtain ⟨k,hk,hd⟩ := ((eventually_ge_atTop n).and
      (hlim.eventually_lt_const (ENNReal.ofReal_pos.mpr zero_lt_one))).exists
    have bound := combine t (u (φ k)) a (hS.1 _ (hu _)).1 (hS.1 _ ha).1 1 R zero_le_one
      ENNReal.toReal_nonneg hd.le hR
    have hn' : (n:ℝ) ≤ (φ k:ℝ) := by exact_mod_cast hk.trans (hφ.id_le k)
    exact (hnorm (φ k)).not_ge (bound.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have ridgeDensity : UniversalApproximation.Leshno.DenselyApproximates σ := by
    apply UniversalApproximation.Leshno.leshno_dense
      (UniversalApproximation.Leshno.ClassM.of_continuous hσ.2.2.continuous)
    intro hp
    obtain ⟨p, he⟩ := UniversalApproximation.Leshno.isPolynomialFun_of_continuous_of_aePolynomial
      hσ.2.2.continuous hp
    exact hσ.1 ⟨p, fun x => congrFun he x⟩
  obtain ⟨_,_,_,N,htrunc⟩ := FourierNeuralOperator.certifiedReduction.compactProjection s' _ imageCompact (ε/16) (by positivity)
  let U := (Fin d → ℤ) → ιa → ℂ
  let X := Fin d → ℝ
  let C := fourierCoeff '' K
  have hC : IsCompact C := by
    apply isCompact_iff_isSeqCompact.2
    intro y hy
    choose v hv he using hy
    obtain ⟨a,ha,φ,hφ,hlim⟩ := hK.2 v hv
    refine ⟨fourierCoeff a,⟨a,ha,rfl⟩,φ,hφ,?_⟩
    change Tendsto (fun n => y (φ n)) _ _
    simpa only [he] using coeffLimitRaw s (fun n => v (φ n)) a
      (fun n => (hK.1 _ (hv _)).1) (hK.1 a ha).1 hlim
  let target (a : TorusFun d ιa) := fourierProj N (G a)
  have targetLimit (v : ℕ → TorusFun d ιa) (a : TorusFun d ιa)
      (hv : ∀ n, v n ∈ K) (ha : a ∈ K) (hl : Tendsto (fun n => sobolevNorm s (v n - a)) atTop (𝓝 0))
      (x : X) (i : ιu) : Tendsto (fun n => target (v n) x i) atTop (𝓝 (target a x i)) := by
    have hg : Tendsto (fun n => sobolevNorm s' (G (v n) - G a)) atTop (𝓝 0) := by
      apply ENNReal.tendsto_nhds_zero.mpr
      intro e he
      obtain ⟨r,hr,hre⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
      obtain ⟨δ,hδ,hd⟩ := hG.2 a (hK.1 _ ha) r (by exact_mod_cast hr)
      filter_upwards [hl.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)] with n hn
      exact (hd _ (hK.1 _ (hv _)) hn).le.trans (by simpa using hre.le)
    have hh := coeffLimitRaw s' (fun n => G (v n)) (G a)
      (fun n => (hG.1 _ (hK.1 _ (hv n))).1) (hG.1 _ (hK.1 _ ha)).1 hg
    exact Complex.continuous_re.continuousAt.tendsto.comp (tendsto_finsetSum _ fun k _ =>
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hh k) i).mul_const (fourierChar k x)))
  let rep (v : C) := v.property.choose
  have spec (v : C) : rep v ∈ K ∧ fourierCoeff (rep v) = v.val := v.property.choose_spec
  have factor (a) (ha : a ∈ K) (x : X) (i : ιu) :
      target (rep ⟨fourierCoeff a,⟨a,ha,rfl⟩⟩) x i = target a x i := by
    let v : C := ⟨fourierCoeff a,⟨a,ha,rfl⟩⟩
    have hz : sobolevNorm s (rep v - a) = 0 := by
      have hcoeff (k : Fin d → ℤ) (j : ιa) : fourierCoeff (rep v - a) k j = 0 := by
        rw [coeffSub _ _ (hK.1 _ (spec v).1).1 (hK.1 _ ha).1]
        exact sub_eq_zero.mpr (congrFun (congrFun (spec v).2 k) j)
      simp only [sobolevNorm,hcoeff,nnnorm_zero,ENNReal.coe_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,tsum_zero,ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1:ℝ)/2)]
    exact tendsto_nhds_unique tendsto_const_nhds
      (targetLimit (fun _ => rep v) a (fun _ => (spec v).1) ha (by simpa only [hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ENNReal)) atTop (𝓝 0))) x i)
  let J := Fin d → Fin (2*N+1)
  let coords (v : C) (j : J) (i : ιu) : ℝ :=
    target (rep v) (gridPoint N j) i
  have hcoords : Continuous coords := by
    apply continuous_iff_isClosed.mpr
    intro S hS
    apply IsCompact.isClosed
    apply isCompact_iff_isSeqCompact.2
    intro y hy
    obtain ⟨a,ha,φ,hφ,hlim⟩ := hK.2 (fun n => rep (y n)) (fun n => (spec _).1)
    let z : C := ⟨fourierCoeff a,⟨a,ha,rfl⟩⟩
    have hval : Tendsto (fun n => y (φ n)) atTop (𝓝 z) := by
      apply tendsto_subtype_rng.mpr
      simpa only [fun z => (spec z).2] using coeffLimitRaw s (fun n => rep (y (φ n))) a
        (fun n => (hK.1 _ (spec _).1).1) (hK.1 _ ha).1 hlim
    refine ⟨z, ?_, φ,hφ,hval⟩
    apply hS.mem_of_tendsto (b := atTop) (f := fun n => coords (y (φ n))) _ (Eventually.of_forall fun n => hy _)
    exact tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun i => by
      change Tendsto (fun n => target (rep (y (φ n))) _ _) _ (𝓝 (target (rep z) _ _))
      rw [factor a ha]
      exact targetLimit _ _ (fun n => (spec _).1) ha hlim _ _
  obtain ⟨E,hE⟩ := (⟨coords,hcoords⟩ : C(↥C, J → ιu → ℝ)).exists_restrict_eq hC.isClosed
  have nodeInj : Function.Injective (@gridPoint d N) := by
    intro j k h
    funext l
    apply Fin.ext
    have he := congrFun h l
    simp only [gridPoint, div_left_inj' (by positivity : (2*(N:ℝ)+1) ≠ 0),
      mul_right_inj' Real.two_pi_pos.ne'] at he
    exact_mod_cast he
  let raw (v : U) : TorusFun d ιu := Function.extend (gridPoint N) (E v) 0
  have rawNode (v : U) (j : J) : raw v (gridPoint N j) = E v j := nodeInj.extend_apply _ _ _
  have trueData (a) (ha : a ∈ K) (j : J) (i : ιu) :
      E (fourierCoeff a) j i = target a (gridPoint N j) i := by
    let v : C := ⟨fourierCoeff a, ⟨a,ha,rfl⟩⟩
    exact (congrArg (fun g : C(↥C,J → ιu → ℝ) => g v j i) hE).trans (factor a ha _ _)
  obtain ⟨repro, quadrature, nodeInterp⟩ := gridFacts d
  have polyMono {I : Type} (m n : ℕ) (h : m ≤ n) (v : TorusFun d I) (hv : IsTrigPoly m v) :
      IsTrigPoly n v := by
    have sub : freqBox d m ⊆ freqBox d n := by
      intro k hk
      simp only [freqBox,Fintype.mem_piFinset,Finset.mem_Icc] at hk ⊢
      intro j
      specialize hk j
      omega
    intro i
    obtain ⟨c,hc⟩ := hv i
    refine ⟨fun k => if k ∈ freqBox d m then c k else 0, fun x => ?_⟩
    rw [← Finset.sum_subset sub (f := fun k => (if k ∈ freqBox d m then c k else 0)*fourierChar k x)
      (fun k _ hk => by simp [hk])]
    exact (hc x).trans (Finset.sum_congr rfl (fun k hk => by simp [hk]))
  have projPoly {I : Type} (m : ℕ) (v : TorusFun d I) : IsTrigPoly m (fourierProj m v) :=
    fun i => ⟨_,fun x => projExpansion m v x i⟩
  have interpPoly {I : Type} (m : ℕ) (v : TorusFun d I) : IsTrigPoly m (interp m v) :=
    fun i => ⟨_,fun x => interpExpansion v m x i⟩
  obtain ⟨δ,hδ,hsmall⟩ := gridApprox N (ε/16) (by positivity)
  obtain ⟨B,hB,hKB⟩ := compactBound s K hK
  obtain ⟨uniformProj, R,hR⟩ := inputTools (ιa := ιa) s B hs hB charCont ortho
  let sample (D : ℕ) (a : TorusFun d ιa) := fun (k : ↥(freqBox d D)) i => dft D a k.val i
  let pad (D : ℕ) (y : ↥(freqBox d D) → ιa → ℂ) : U := fun k => if h : k ∈ freqBox d D then y ⟨k,h⟩ else 0
  have good : ∀ᶠ D in atTop, ∀ a ∈ K, dist (E (fourierCoeff a)) (E (pad D (sample D a))) < δ := by
    by_contra! bad
    have hbad := frequently_atTop.1 bad
    choose D hD a ha herr using hbad
    obtain ⟨w,hw,φ,hφ,hlim⟩ := hK.2 a ha
    have hDlim := (tendsto_atTop_mono hD tendsto_id).comp hφ.tendsto_atTop
    have hc := coeffLimitRaw s (fun n => a (φ n)) w (fun n => (hK.1 _ (ha _)).1) (hK.1 _ hw).1 hlim
    have hd : Tendsto (fun n => pad (D (φ n)) (sample (D (φ n)) (a (φ n)))) atTop (𝓝 (fourierCoeff w)) := by
      apply tendsto_pi_nhds.2
      intro k
      apply tendsto_pi_nhds.2
      intro i
      apply Metric.tendsto_nhds.2
      intro e he
      let M := ∑ j, (k j).natAbs
      filter_upwards [hDlim.eventually_ge_atTop M, hDlim.eventually (uniformProj (e/8) (by positivity)),
        Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc k) i) (e/2) (by positivity)] with n hn hp hn'
      let L := D (φ n)
      have hk : k ∈ freqBox d L := by
        simp only [freqBox,Fintype.mem_piFinset,Finset.mem_Icc]
        intro j
        have hj := (Finset.single_le_sum (f := fun t => (k t).natAbs)
          (fun t _ => Nat.zero_le _) (Finset.mem_univ j)).trans hn
        change (k j).natAbs ≤ L at hj
        omega
      have hd := coeffStability L (a (φ n)) (fourierProj L (a (φ n))) k i (e/8)
        (fun j => hp _ (hK.1 _ (ha _)).1 (hKc _ (ha _)) (hKB _ (ha _)) _ (nodeInBox L j) i)
      obtain ⟨disc,_,_,_,_,_⟩ := gridTools d
      rw [disc L _ i (fun k => fourierCoeff (a (φ n)) k i) (fun x => projExpansion L _ x i) k hk] at hd
      change dist (pad L (sample L (a (φ n))) k i) _ < e
      simp only [pad,hk,↓reduceDIte,sample]
      have tri := dist_triangle (dft L (a (φ n)) k i) (fourierCoeff (a (φ n)) k i) (fourierCoeff w k i)
      rw [← dist_eq_norm] at hd
      exact tri.trans_lt ((add_lt_add_of_le_of_lt hd hn').trans_le (by linarith only [he]))
    have limit := (E.continuous.continuousAt.tendsto.comp hc).dist (E.continuous.continuousAt.tendsto.comp hd)
    rw [dist_self] at limit
    obtain ⟨n,hn⟩ := (limit.eventually_lt_const hδ).exists
    exact (herr (φ n)).not_gt hn
  obtain ⟨D,hD,hDN⟩ := (good.and (eventually_ge_atTop (N+1))).exists
  let V := ↥(freqBox d D) → ιa → ℂ
  let model (v : V) := interp N (raw (pad D v))
  have hmodel (a) (ha : a ∈ K) : sobolevNorm s' (target a - model (sample D a)) < ENNReal.ofReal (ε/16) := by
    apply hsmall (target a) _ (repro N _ (projPoly N _))
    intro j i
    rw [rawNode, ← trueData a ha j i, ← Real.dist_eq]
    exact (dist_pi_le_iff hδ.le).1 ((dist_pi_le_iff hδ.le).1 (hD a ha).le j) i
  let S := Metric.closedBall (0:V) (max R 0)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hsample (a) (ha : a ∈ K) : sample D a ∈ S := by
    apply (dist_pi_le_iff (le_max_right R 0)).2
    intro k
    apply (dist_pi_le_iff (le_max_right R 0)).2
    intro i
    change dist (dft D a k.val i) 0 ≤ max R 0
    have hz := coeffStability D a 0 k.val i (max R 0) (fun j => by
      simpa only [Pi.zero_apply, sub_zero] using (hR a (hK.1 a ha).1 (hKc a ha) (hKB a ha) _
        (nodeInBox D j) i).trans (le_max_left R 0))
    simpa only [dist_zero_right,dft,Pi.zero_apply,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero] using hz
  have hpad : Continuous (pad D) := by
    apply continuous_pi
    intro k
    by_cases hk : k ∈ freqBox d D
    · simpa only [pad,hk,↓reduceDIte] using (continuous_apply (⟨k,hk⟩ : ↥(freqBox d D)) : Continuous (fun y : V => y ⟨k,hk⟩))
    · simp only [pad,hk,↓reduceDIte]
      exact continuous_const
  have hmodelCont (i : ιu) : Continuous (fun z : V × X => model z.1 z.2 i) := by
    simp only [model,interp,dft,rawNode]
    apply Complex.continuous_re.comp
    apply continuous_finsetSum
    intro k _
    refine Continuous.mul ?_ ((charCont _).comp continuous_snd)
    apply continuous_const.mul
    apply continuous_finsetSum
    intro j _
    exact (Complex.continuous_ofReal.comp (((continuous_apply i).comp ((continuous_apply j).comp (E.continuous.comp hpad))).comp continuous_fst)).mul continuous_const
  obtain ⟨ζ,hζ,hgrid⟩ := gridApprox D (ε/16) (by positivity)
  obtain ⟨H,q,b,c,hridge⟩ := fitRidges D S hS model hmodelCont ζ hζ ridgeDensity
  obtain ⟨net,heval,hnetpoly⟩ := sampledRidges D H D le_rfl (by omega) q b c
  refine ⟨net, fun a ha => ?_⟩
  let w := model (sample D a)
  let z := net.eval σ a
  have hw : IsTrigPoly D w := polyMono N D (by omega) _ (interpPoly N _)
  have hz : IsTrigPoly D z := hnetpoly a
  have hlast : sobolevNorm s' (w-z) < ENNReal.ofReal (ε/16) := by
    rw [← repro D z hz]
    apply hgrid w z (repro D w hw)
    intro j i
    rw [show z (gridPoint D j) i = _ from heval a j i]
    exact (hridge _ (hsample a ha) _ (nodeInBox D j) i).le
  let p := target a
  have hp : MemL2 p := polyMem N _ (projPoly N _)
  have hw₂ := polyMem D _ hw
  have hz₂ := polyMem D _ hz
  have h₂ := combine s' (p-z) (w-z) (fun i => (hp i).sub (hz₂ i)) (fun i => (hw₂ i).sub (hz₂ i))
    (ε/16) (ε/16) (by positivity) (by positivity)
    (by rw [sub_sub_sub_cancel_right]; exact (hmodel a ha).le) hlast.le
  have h₁ := combine s' (G a-z) (p-z) (fun i => ((hG.1 a (hK.1 a ha)).1 i).sub (hz₂ i))
    (fun i => (hp i).sub (hz₂ i)) (ε/16) (2*(ε/16+ε/16)) (by positivity) (by positivity)
    (by rw [sub_sub_sub_cancel_right]; exact (htrunc N le_rfl _ ⟨a,ha,rfl⟩).le) h₂
  exact h₁.trans (ENNReal.ofReal_le_ofReal (by linarith only [hε]))
where
  gridTools (d : ℕ) :
      (∀ (N : ℕ) {ι : Type} (v : TorusFun d ι) (i : ι)
        (c : (Fin d → ℤ) → ℂ), (∀ x, (v x i : ℂ) = ∑ k ∈ freqBox d N, c k * fourierChar k x) →
        ∀ t ∈ freqBox d N, dft N v t i = c t) ∧
      (∀ (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v), interp N v = v) ∧
      (∀ (k l : Fin d → ℤ), ((((2*Real.pi)^d)⁻¹ : ℝ) : ℂ) *
      (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
        if k = l then 1 else 0) ∧
      (∀ (k : Fin d → ℤ), Continuous (fourierChar k)) ∧
      (∀ (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v)
      (i : ι) (l : Fin d → ℤ) (hl : l ∈ freqBox d N), fourierCoeff v l i = dft N v l i) ∧
      (∀ (N : ℕ) {ι : Type} (v : TorusFun d ι) (j : Fin d → Fin (2*N+1)) (i : ι), interp N v (gridPoint N j) i = v (gridPoint N j) i) := by
    classical
    clear * - d
    have gridOrth (q : ℕ) (hq : q ≠ 0) (k : ℤ) :
        let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / q)
        ∑ j : Fin q, (z ^ k) ^ (j : ℕ) =
          (if (q : ℤ) ∣ k then (q : ℂ) else 0) := by
      dsimp only
      let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / q)
      have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q hq
      change (∑ j : Fin q, (z ^ k) ^ (j : ℕ)) = _
      by_cases hk : (q : ℤ) ∣ k
      · simp [hk, (hz.zpow_eq_one_iff_dvd k).mpr hk]
      rw [if_neg hk, Fin.sum_univ_eq_sum_range (fun n => (z ^ k) ^ n)]
      have hn : z ^ k ≠ 1 := fun h => hk ((hz.zpow_eq_one_iff_dvd k).mp h)
      have hp : (z ^ k) ^ q = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hz.zpow_eq_one, one_zpow]
      exact (mul_eq_zero.mp ((geom_sum_mul (z ^ k) q).trans
        (by rw [hp, sub_self]))).resolve_right (sub_ne_zero.mpr hn)
    have gridChar (N : ℕ) (k : Fin d → ℤ) (j : Fin d → Fin (2*N+1)) :
        fourierChar k (gridPoint N j) =
          ∏ i, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2*N+1 : ℕ) : ℂ)) ^
            (k i)) ^ (j i : ℕ) := by
      unfold fourierChar pairing gridPoint
      push_cast
      rw [Finset.sum_mul, Complex.exp_sum]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
      congr 1
      ring
    have gridCharSum (N : ℕ) (k : Fin d → ℤ) :
        ∑ j : Fin d → Fin (2*N+1), fourierChar k (gridPoint N j) =
          ∏ i, (if ((2*N+1 : ℕ) : ℤ) ∣ k i then ((2*N+1 : ℕ) : ℂ) else 0) := by
      simp only [gridChar]
      rw [← Fintype.prod_sum (fun (i : Fin d) (j : Fin (2*N+1)) =>
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2*N+1 : ℕ) : ℂ)) ^ k i) ^ (j : ℕ))]
      apply Finset.prod_congr rfl
      intro i _
      exact gridOrth _ (by omega) _
    have gridGram (N : ℕ) (k t : Fin d → ℤ) (hk : k ∈ freqBox d N) (ht : t ∈ freqBox d N) :
        ∑ j : Fin d → Fin (2*N+1), fourierChar k (gridPoint N j) *
            fourierChar (-t) (gridPoint N j) =
          if k = t then ((2*N+1 : ℕ) : ℂ)^d else 0 := by
      have mulChar (x : Fin d → ℝ) :
          fourierChar k x * fourierChar (-t) x = fourierChar (k-t) x := by
        unfold fourierChar pairing
        rw [← Complex.exp_add, ← add_mul]
        congr 2
        push_cast
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp
        ring
      simp only [mulChar, gridCharSum]
      by_cases h : k = t
      · subst t
        simp
      rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, k i ≠ t i := by simpa [funext_iff] using h
      have hki := (Fintype.mem_piFinset.mp hk) i
      have hti := (Fintype.mem_piFinset.mp ht) i
      simp only [Finset.mem_Icc] at hki hti
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply if_neg
      intro hdiv
      have he := Int.eq_zero_of_abs_lt_dvd hdiv (by
        simp only [Pi.sub_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          abs_lt]
        clear * - hki hti
        omega)
      exact hi (sub_eq_zero.mp he)
    have discreteCoeff (N : ℕ) {ι : Type} (v : TorusFun d ι) (i : ι)
        (c : (Fin d → ℤ) → ℂ) (hc : ∀ x, (v x i : ℂ) = ∑ k ∈ freqBox d N, c k * fourierChar k x)
        (t : Fin d → ℤ) (ht : t ∈ freqBox d N) : dft N v t i = c t := by
        unfold dft
        simp_rw [hc, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun k hk => congrArg (c k * ·) (gridGram N k t hk ht))]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', ht, if_true]
        push_cast
        have hn : (2 * (N : ℂ) + 1) ≠ 0 := by
          exact_mod_cast (show 2*N+1 ≠ 0 by omega)
        field_simp [hn]
    have interpReproduces (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v) :
        interp N v = v := by
      funext x i
      obtain ⟨c, hc⟩ := hv i
      unfold interp
      rw [Finset.sum_congr rfl (fun k hk => by rw [discreteCoeff N v i c hc k hk]), ← hc]
      rfl
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := Real.two_pi_pos
    have ortho (k l : Fin d → ℤ) : (((T^d)⁻¹ : ℝ) : ℂ) *
        (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
          if k = l then 1 else 0 := by
      letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
      have liftChar (j : Fin d → ℤ) (t : UnitAddTorus (Fin d)) :
          fourierChar j (AetherFourier.representative t) = UnitAddTorus.mFourier j t := by
        let x := (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val
        have hx : (fun i => (x i : UnitAddCircle)) = t :=
          (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
        exact (AetherFourier.char_scale j x).symm.trans (congrArg (UnitAddTorus.mFourier j) hx)
      rw [← AetherFourier.integral_transport (fun x => fourierChar k x * fourierChar (-l) x)]
      simp_rw [liftChar,UnitAddTorus.mFourier_neg]
      have H := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) l k
      rw [ContinuousMap.inner_toLp] at H
      simpa only [show (l = k) ↔ k = l from eq_comm] using H
    have charCont (k : Fin d → ℤ) : Continuous (fourierChar k) := by
      unfold fourierChar pairing
      fun_prop
    have exactQuadrature (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v)
        (i : ι) (l : Fin d → ℤ) (hl : l ∈ freqBox d N) : fourierCoeff v l i = dft N v l i := by
      obtain ⟨c, hc⟩ := hv i
      rw [discreteCoeff N v i c hc l hl]
      unfold fourierCoeff
      simp_rw [hc, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
        rw [Finset.mul_sum]
        change (∑ k ∈ freqBox d N, (((T^d)⁻¹ : ℝ) : ℂ) * (c k * _)) = _
        simp_rw [mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (c _), ortho]
        simp [hl, mul_ite]
      · intro k _
        exact ((continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc)
    have nodeInterp (N : ℕ) {ι : Type} (v : TorusFun d ι) (j : Fin d → Fin (2*N+1)) (i : ι) :
        interp N v (gridPoint N j) i = v (gridPoint N j) i := by
      let K := ↥(freqBox d N)
      let J := Fin d → Fin (2*N+1)
      let scale : ℂ := ((((2 * N + 1 : ℝ)^d)⁻¹ : ℝ) : ℂ)
      let analysisM : Matrix K J ℂ := fun k node => scale * fourierChar (-k.val) (gridPoint N node)
      let synth : Matrix J K ℂ := fun node k => fourierChar k.val (gridPoint N node)
      have cards : Fintype.card K = Fintype.card J := by
        have hc : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2*N+1 := by omega
        calc
          _ = (freqBox d N).card := Fintype.card_coe _
          _ = _ := by simp only [J, freqBox, Fintype.card_piFinset, Int.card_Icc, hc,
          Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have leftInv : analysisM * synth = 1 := by
        apply Matrix.ext
        intro k l
        change (∑ node : Fin d → Fin (2*N+1), (scale * fourierChar (-k.val) (gridPoint N node)) *
          fourierChar l.val (gridPoint N node)) = (1 : Matrix K K ℂ) k l
        simp only [mul_assoc, ← Finset.mul_sum]
        simp_rw [mul_comm (fourierChar (-k.val) _) (fourierChar l.val _)]
        rw [gridGram N _ _ l.property k.property]
        by_cases h : k = l
        · subst l
          simp [Matrix.one_apply, scale, show 2*(N : ℂ)+1 ≠ 0 by exact_mod_cast (show 2*N+1 ≠ 0 by omega)]
        · simp [Matrix.one_apply, h, show l.val ≠ k.val from fun he => h (Subtype.ext he.symm)]
      have rightInv := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq cards)).mp leftInv
      let samples : J → ℂ := fun node => (v (gridPoint N node) i : ℂ)
      have coeff (k : K) : analysisM.mulVec samples k = dft N v k.val i := by
        simp only [Matrix.mulVec, dotProduct, analysisM, samples, mul_assoc, ← Finset.mul_sum, dft, scale]
        congr 1
        apply Finset.sum_congr rfl
        intro node _
        exact mul_comm _ _
      have recov := congrFun (Matrix.mulVec_mulVec samples synth analysisM) j
      rw [rightInv, Matrix.one_mulVec] at recov
      change (∑ k : K, fourierChar k.val (gridPoint N j) * analysisM.mulVec samples k) = _ at recov
      simp_rw [coeff, mul_comm (fourierChar _ _) (dft _ _ _ _)] at recov
      exact congrArg Complex.re ((Finset.sum_coe_sort (freqBox d N)
        (fun k => dft N v k i * fourierChar k (gridPoint N j))).symm.trans recov)
    exact ⟨@discreteCoeff, @interpReproduces, @ortho, @charCont, @exactQuadrature, @nodeInterp⟩
  gridFacts (d : ℕ) :
      (∀ N {I : Type} (v : TorusFun d I), IsTrigPoly N v → interp N v = v) ∧
      (∀ N {I : Type} (v : TorusFun d I), IsTrigPoly N v → ∀ i k, k ∈ freqBox d N → fourierCoeff v k i = dft N v k i) ∧
      (∀ N {I : Type} (v : TorusFun d I) j i, interp N v (gridPoint N j) i = v (gridPoint N j) i) := by
    obtain ⟨_,a,_,_,b,c⟩ := gridTools d
    exact ⟨@a,@b,@c⟩
  nodeInBox (N : ℕ) (j : Fin d → Fin (2*N+1)) : gridPoint N j ∈ torusBox d := by
    constructor <;> intro axis
    · dsimp [gridPoint]; positivity
    · change 2*Real.pi*((j axis : ℕ) : ℝ)/(2*N+1) ≤ 2*Real.pi
      apply (div_le_iff₀ (by positivity)).2
      apply mul_le_mul_of_nonneg_left _ Real.two_pi_pos.le
      exact_mod_cast (j axis).isLt.le
  coeffSub {ι : Type} (v w : TorusFun d ι) (hv : MemL2 v) (hw : MemL2 w) (k) (i) :
      fourierCoeff (v-w) k i = fourierCoeff v k i - fourierCoeff w k i :=
    FourierNeuralOperator.certifiedReduction.coeffSub v w hv hw k i
  coeffLimitRaw {ι : Type} [Fintype ι] (t : ℝ)
      (v : ℕ → TorusFun d ι) (w : TorusFun d ι) (hv : ∀ n, MemL2 (v n)) (hw : MemL2 w)
      (hlim : Tendsto (fun n => sobolevNorm t (v n - w)) atTop (𝓝 0)) :
      Tendsto (fun (n : ℕ) (k : Fin d → ℤ) (i : ι) => fourierCoeff (v n) k i)
        atTop (𝓝 (fun (k : Fin d → ℤ) (i : ι) => fourierCoeff w k i)) := by
    classical
    clear * - t v w hv hw hlim coeffSub
    change Tendsto (fun (n : ℕ) (k : Fin d → ℤ) (i : ι) => fourierCoeff (v n) k i)
      atTop (𝓝 (fun (k : Fin d → ℤ) (i : ι) => fourierCoeff w k i))
    have coeffBound (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) :
        ENNReal.ofReal ((2 * Real.pi)^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^t)) *
          (‖fourierCoeff v k i‖₊ : ENNReal)^2 ≤ (sobolevNorm t v)^2 := by
      unfold sobolevNorm
      have hsquare (z : ENNReal) : (z ^ ((1:ℝ)/2))^2 = z := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [hsquare]
      apply le_trans _ (ENNReal.le_tsum k)
      exact mul_le_mul' (le_refl _) (Finset.single_le_sum (f := fun j =>
        (‖fourierCoeff v k j‖₊ : ENNReal)^2) (fun j _ => bot_le) (Finset.mem_univ i))
    let T : ℝ := 2*Real.pi
    have hT : 0 < T := Real.two_pi_pos
    apply tendsto_pi_nhds.2
    intro k
    apply tendsto_pi_nhds.2
    intro i
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let W := T^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^t)
    have hW : 0 < W := by dsimp [W]; positivity
    have H := hlim.eventually_lt_const (show (0 : ENNReal) < ENNReal.ofReal (Real.sqrt W * δ)
      from ENNReal.ofReal_pos.mpr (mul_pos (Real.sqrt_pos.2 hW) hδ))
    filter_upwards [H] with n hn
    rw [dist_eq_norm]
    change ‖fourierCoeff (v n) k i - fourierCoeff w k i‖ < δ
    rw [← coeffSub _ _ (hv n) hw]
    let z := fourierCoeff (v n - w) k i
    change ‖z‖ < δ
    have hh := (coeffBound (v n-w) k i).trans_lt (show _ ^ (2:ℕ) < ENNReal.ofReal (Real.sqrt W * δ)^2 by
      simpa only [ENNReal.rpow_natCast] using ENNReal.rpow_lt_rpow hn (show 0 < ((2:ℕ):ℝ) by norm_num))
    change ENNReal.ofReal W * (‖z‖₊ : ENNReal)^2 < _ at hh
    rw [show (‖z‖₊ : ENNReal) = ENNReal.ofReal ‖z‖ from (ofReal_norm z).symm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hW.le,
      ← ENNReal.ofReal_pow (mul_pos (Real.sqrt_pos.2 hW) hδ).le] at hh
    have h := ENNReal.ofReal_lt_ofReal_iff'.mp hh
    rw [mul_pow, Real.sq_sqrt hW.le] at h
    have hs := lt_of_mul_lt_mul_left h.1 hW.le
    nlinarith only [hs,norm_nonneg z,hδ]

  inputTools {d : ℕ} {ιa : Type} [Fintype ιa] (s B : ℝ) (hs : (d : ℝ)/2 < s) (hB : 0 < B)
      (charCont : ∀ k : Fin d → ℤ, Continuous (fourierChar k))
      (orth : ∀ k l : Fin d → ℤ, ((((2*Real.pi)^d)⁻¹ : ℝ) : ℂ) *
    (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) = if k = l then 1 else 0) :
      (∀ (δ : ℝ) (hδ : 0 < δ), ∀ᶠ N in atTop, ∀ a : TorusFun d ιa, MemL2 a → ContinuousOn a (torusBox d) →
        sobolevNorm s a ≤ ENNReal.ofReal B → ∀ x ∈ torusBox d, ∀ i,
          |a x i - fourierProj N a x i| ≤ δ) ∧
      (∃ R : ℝ, ∀ a : TorusFun d ιa, MemL2 a → ContinuousOn a (torusBox d) →
        sobolevNorm s a ≤ ENNReal.ofReal B → ∀ x ∈ torusBox d, ∀ i, |a x i| ≤ R) := by
    classical
    clear * - s B hs hB charCont orth negCoeff negChar
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := by dsimp [T]; positivity
    have ortho : ∀ k l : Fin d → ℤ, (((T^d)⁻¹ : ℝ) : ℂ) *
    (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) = if k = l then 1 else 0 := orth
    let basis := PiLp.basisFun 2 ℝ (Fin d)
    let lattice := Submodule.span ℤ (Set.range basis)
    let ib := basis.restrictScalars ℤ
    let e : lattice ≃ₗ[ℤ] (Fin d → ℤ) := ib.equivFun
    have latticeRank : Module.finrank ℤ lattice = d := by
      rw [Module.finrank_eq_card_basis ib, Fintype.card_fin]
    have summableInversePower :
        Summable (fun k : Fin d → ℤ => (∑ j, (k j : ℝ)^2) ^ (-s)) := by
      apply e.toEquiv.summable_iff.mp
      have H := ZLattice.summable_norm_rpow lattice (-2*s) (by rw [latticeRank]; linarith)
      apply H.congr
      intro z
      have coord (j : Fin d) : ((e z j : ℤ) : ℝ) = (z.val j) :=
        basis.restrictScalars_repr_apply ℤ z j
      change ‖z‖ ^ (-2*s) = (∑ j, (e z j : ℝ)^2) ^ (-s)
      simp_rw [coord]
      rw [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe,
        ← Real.rpow_natCast_mul (norm_nonneg _)]
      norm_num
    have summableInverseWeight : Summable (fun k : Fin d → ℤ =>
        (1 + (∑ j, (k j : ℝ)^2) ^ s)⁻¹) := by
      apply Summable.of_norm_bounded_eventually summableInversePower
      filter_upwards [Filter.le_cofinite_iff_eventually_ne.mp
        (le_refl (Filter.cofinite : Filter (Fin d → ℤ))) 0] with k hk
      obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by simpa [funext_iff] using hk
      have hp : 0 < ∑ j, (k j : ℝ)^2 := Finset.sum_pos'
        (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hj)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hp.le]
      apply (inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hp s)).2
      linarith
    let weight (k : Fin d → ℤ) : ℝ := 1 + (∑ j, (k j : ℝ)^2)^s
    have weightPos (k) : 0 < weight k := by dsimp [weight]; positivity
    have finiteTail (η : ℝ) (hη : 0 < η) :
        ∃ S : Finset (Fin d → ℤ), ∀ U, Disjoint U S → ∀ c : (Fin d → ℤ) → ℂ,
          (∑ k ∈ U, ‖c k‖)^2 ≤ η * ∑ k ∈ U, weight k * ‖c k‖^2 := by
      obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp summableInverseWeight η hη
      refine ⟨S, ?_⟩
      intro U hU c
      have htail : ∑ k ∈ U, (weight k)⁻¹ ≤ η :=
        (le_abs_self _).trans (hS U hU).le
      have H := Finset.sum_mul_sq_le_sq_mul_sq U (fun k => (Real.sqrt (weight k))⁻¹)
        (fun k => Real.sqrt (weight k) * ‖c k‖)
      have hp (k) : Real.sqrt (weight k) ≠ 0 := (Real.sqrt_pos.2 (weightPos k)).ne'
      simp only [inv_mul_cancel_left₀ (hp _), inv_pow, mul_pow, Real.sq_sqrt (weightPos _).le] at H
      exact H.trans (mul_le_mul_of_nonneg_right htail (Finset.sum_nonneg fun k _ =>
        mul_nonneg (weightPos k).le (sq_nonneg _)))
    let V := T^d / 2
    have hV : 0 < V := by dsimp [V]; positivity
    have energyBound (a : TorusFun d ιa) (hb : sobolevNorm s a ≤ ENNReal.ofReal B)
        (i : ιa) (U : Finset (Fin d → ℤ)) :
        ∑ k ∈ U, weight k * ‖fourierCoeff a k i‖^2 ≤ B^2 / V := by
      apply (le_div_iff₀ hV).2
      rw [mul_comm, Finset.mul_sum]
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hV.le
        (mul_nonneg (weightPos k).le (sq_nonneg _))), ENNReal.ofReal_pow hB.le]
      refine le_trans ?_ (pow_le_pow_left' hb 2)
      have halfSquare (z : ENNReal) : (z ^ ((1 : ℝ)/2))^2 = z := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [sobolevNorm, halfSquare]
      refine le_trans (Finset.sum_le_sum ?_) (ENNReal.sum_le_tsum U)
      intro k _
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hV.le (weightPos k).le),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      exact mul_le_mul' le_rfl (Finset.single_le_sum (f := fun j => (‖fourierCoeff a k j‖₊ : ENNReal)^2)
        (fun _ _ => bot_le) (Finset.mem_univ i))
    have uniformTail (δ : ℝ) (hδ : 0 < δ) :
        ∃ S : Finset (Fin d → ℤ), ∀ U, Disjoint U S → ∀ a : TorusFun d ιa,
          sobolevNorm s a ≤ ENNReal.ofReal B → ∀ i,
            ∑ k ∈ U, ‖fourierCoeff a k i‖ < δ := by
      let C := B^2 / V
      have hC : 0 < C := by dsimp [C]; positivity
      let η := δ^2 / (2*C)
      have hη : 0 < η := by dsimp [η]; positivity
      obtain ⟨S, hS⟩ := finiteTail η hη
      refine ⟨S, fun U hU a hb i => ?_⟩
      have H := (hS U hU (fun k => fourierCoeff a k i)).trans
        (mul_le_mul_of_nonneg_left (energyBound a hb i U) hη.le)
      change _ ≤ η*C at H
      have he : η*C = δ^2/2 := by dsimp [η]; field_simp
      rw [he] at H
      by_contra! hn
      have hsq := pow_le_pow_left₀ hδ.le hn 2
      nlinarith only [H,hsq,sq_pos_of_pos hδ]
    have absCoeffs (a : TorusFun d ιa) (hb : sobolevNorm s a ≤ ENNReal.ofReal B) (i : ιa) :
        Summable fun k => ‖fourierCoeff a k i‖ := by
      apply summable_iff_vanishing_norm.mpr
      intro δ hδ
      obtain ⟨S, hS⟩ := uniformTail δ hδ
      refine ⟨S, fun U hU => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact hS U hU a hb i
    have continuousSeries (a : TorusFun d ιa) (hb : sobolevNorm s a ≤ ENNReal.ofReal B) (i : ιa) :
        Continuous fun x => ∑' k, fourierCoeff a k i * fourierChar k x := by
      apply continuous_tsum (fun k => continuous_const.mul (charCont k)) (absCoeffs a hb i)
      intro k x
      simp [fourierChar, Complex.norm_exp_ofReal_mul_I]
    have seriesCoeff (c : (Fin d → ℤ) → ℂ) (hc : Summable fun k => ‖c k‖)
        (l : Fin d → ℤ) :
        (((T^d)⁻¹ : ℝ) : ℂ) * (∫ x in torusBox d,
          (∑' k, c k * fourierChar k x) * fourierChar (-l) x) = c l := by
      let f (k : Fin d → ℤ) (x : Fin d → ℝ) := c k * (fourierChar k x * fourierChar (-l) x)
      have hf (k) : Integrable (f k) (torusMeasure d) :=
        (continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc
      have hnorm (k x) : ‖f k x‖ = ‖c k‖ := by
        simp [f, norm_mul, fourierChar, Complex.norm_exp_ofReal_mul_I]
      have hsum : Summable fun k => ∫ x, ‖f k x‖ ∂torusMeasure d := by
        simp_rw [hnorm, integral_const, smul_eq_mul]
        exact hc.mul_left _
      have hx (x) : (∑' k, c k * fourierChar k x) * fourierChar (-l) x = ∑' k, f k x := by
        simp only [f, ← mul_assoc, tsum_mul_right]
      simp_rw [hx]
      rw [← integral_tsum_of_summable_integral_norm hf hsum, ← tsum_mul_left]
      have ht (k) : (((T^d)⁻¹ : ℝ) : ℂ) * (∫ x, f k x ∂torusMeasure d) =
          if k = l then c k else 0 := by
        simp only [f, integral_const_mul, mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (c k),
          ortho, mul_ite, mul_one, mul_zero]
      simp_rw [ht]
      simp
    let series (a : TorusFun d ιa) : TorusFun d ιa := fun x i =>
      (∑' k, fourierCoeff a k i * fourierChar k x).re
    have seriesReal (a : TorusFun d ιa) (x) (i) :
        (series a x i : ℂ) = ∑' k, fourierCoeff a k i * fourierChar k x := by
      let z := ∑' k, fourierCoeff a k i * fourierChar k x
      have hz : starRingEnd ℂ z = z := by
        dsimp only [z]
        rw [RCLike.conj_tsum]
        simp only [map_mul, negCoeff, negChar]
        exact (Equiv.neg (Fin d → ℤ)).tsum_eq (fun k => fourierCoeff a k i * fourierChar k x)
      obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hz
      change (z.re : ℂ) = z
      simp [hr]
    have sameCoeff (a : TorusFun d ιa) (hb : sobolevNorm s a ≤ ENNReal.ofReal B) (l) (i) :
        fourierCoeff (series a) l i = fourierCoeff a l i := by
      unfold fourierCoeff at ⊢
      simp_rw [seriesReal]
      exact seriesCoeff _ (absCoeffs a hb i) l
    have seriesEqOn (a : TorusFun d ιa) (ha : MemL2 a) (hc : ContinuousOn a (torusBox d))
        (hb : sobolevNorm s a ≤ ENNReal.ofReal B) (i : ιa) :
        Set.EqOn (fun x => a x i) (fun x => series a x i) (torusBox d) := by
      letI : IsFiniteMeasure (torusMeasure d) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
      have hcont (j : ιa) : Continuous (fun x => series a x j) :=
        Complex.continuous_re.comp (continuousSeries a hb j)
      have hmS : MemL2 (series a) := fun j =>
        (memLp_two_iff_integrable_sq (hcont j).aestronglyMeasurable).2
          (((hcont j).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      have hmD : MemL2 (a - series a) := fun j => (ha j).sub (hmS j)
      have hz (k) : fourierCoeff (a - series a) k i = 0 := by
        rw [FourierNeuralOperator.certifiedReduction.coeffSub a _ ha hmS, sameCoeff a hb, sub_self]
      have HP := (AetherFourier.box_parseval (a - series a) hmD i).tsum_eq
      simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, tsum_zero] at HP
      have hzInt : (∫ x, ((a - series a) x i)^2 ∂torusMeasure d) = 0 :=
        (mul_eq_zero.mp HP.symm).resolve_left (inv_ne_zero (pow_ne_zero _ hT.ne'))
      have hAE := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ((a-series a) x i))
        ((memLp_two_iff_integrable_sq (hmD i).aestronglyMeasurable).mp (hmD i))).mp hzInt
      apply Measure.eqOn_of_ae_eq (μ := volume) _ ((continuous_apply i).comp_continuousOn hc)
        (hcont i).continuousOn
      · unfold torusBox
        rw [← Set.pi_univ_Icc, interior_pi_set Set.finite_univ, closure_pi_set]
        simp [closure_interior_Icc (ne_of_lt Real.two_pi_pos)]
      · filter_upwards [hAE] with x hx
        exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hx)
    have uniformPolynomialError (δ : ℝ) (hδ : 0 < δ) :
        ∃ S₀ : Finset (Fin d → ℤ), ∀ S, S₀ ⊆ S → ∀ a : TorusFun d ιa, MemL2 a →
          ContinuousOn a (torusBox d) → sobolevNorm s a ≤ ENNReal.ofReal B →
          ∀ x ∈ torusBox d, ∀ i,
            ‖(a x i : ℂ) - ∑ k ∈ S, fourierCoeff a k i * fourierChar k x‖ ≤ δ := by
      obtain ⟨S₀,hS⟩ := uniformTail δ hδ
      refine ⟨S₀, fun S hsub a ha hc hb x hx i => ?_⟩
      let f (k : Fin d → ℤ) := fourierCoeff a k i * fourierChar k x
      have hf (k) : ‖f k‖ = ‖fourierCoeff a k i‖ := by
        simp [f, fourierChar, norm_mul, Complex.norm_exp_ofReal_mul_I]
      have hsum : Summable f := .of_norm (by simpa only [hf] using absCoeffs a hb i)
      have he : a x i = series a x i := seriesEqOn a ha hc hb i hx
      rw [he, seriesReal]
      apply le_of_tendsto (hsum.hasSum.sub_const (∑ k ∈ S, f k) |>.norm)
      filter_upwards [eventually_ge_atTop S] with U hU
      change ‖(∑ k ∈ U, f k) - ∑ k ∈ S, f k‖ ≤ δ
      rw [← Finset.sum_sdiff hU, add_sub_cancel_right]
      exact (norm_sum_le _ _).trans (by simpa only [hf] using
        (hS (U \ S) (Finset.sdiff_disjoint.mono_right hsub) a hb i).le)
    have exhaustive : Tendsto (freqBox d) atTop atTop := by
      apply tendsto_atTop.2
      intro S
      let M := ∑ k ∈ S, ∑ j, (k j).natAbs
      filter_upwards [eventually_ge_atTop M] with N hN
      intro k hk
      simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      have h1 := Finset.single_le_sum (f := fun i => (k i).natAbs)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun q : Fin d → ℤ => ∑ i, (q i).natAbs)
        (fun q _ => Nat.zero_le _) hk
      have hj := h1.trans (h2.trans hN)
      omega
    have uniformProj (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ N in atTop, ∀ a : TorusFun d ιa, MemL2 a → ContinuousOn a (torusBox d) →
          sobolevNorm s a ≤ ENNReal.ofReal B → ∀ x ∈ torusBox d, ∀ i,
            |a x i - fourierProj N a x i| ≤ δ := by
      obtain ⟨S, hS⟩ := uniformPolynomialError δ hδ
      filter_upwards [(tendsto_atTop.1 exhaustive) S] with N hN
      intro a ha hc hb x hx i
      exact (Complex.abs_re_le_norm _).trans (hS _ hN a ha hc hb x hx i)
    refine ⟨uniformProj, ?_⟩
    obtain ⟨N,hN⟩ := (uniformProj 1 zero_lt_one).exists
    let cap k := 1 + (B^2/V) / weight k
    refine ⟨1+∑ k ∈ freqBox d N, cap k, fun a ha hc hb x hx i => ?_⟩
    have hcap k : ‖fourierCoeff a k i‖ ≤ cap k := by
      have he := energyBound a hb i {k}
      rw [Finset.sum_singleton] at he
      have hsq := (le_div_iff₀' (weightPos k)).2 he
      dsimp [cap]
      nlinarith only [hsq,sq_nonneg (‖fourierCoeff a k i‖-1)]
    have hproj : |fourierProj N a x i| ≤ ∑ k ∈ freqBox d N, cap k := by
      apply (Complex.abs_re_le_norm _).trans
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun k _ => by simpa only [norm_mul, fourierChar, Complex.norm_exp_ofReal_mul_I, mul_one] using hcap k
    have ht := abs_add_le (a x i-fourierProj N a x i) (fourierProj N a x i)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add (hN a ha hc hb x hx i) hproj)
  polyMem {I : Type} (N : ℕ) (v : TorusFun d I) (hp : IsTrigPoly N v) : MemL2 v := by
    intro i
    obtain ⟨c,hc⟩ := hp i
    have cont : Continuous (fun x => (v x i : ℂ)) := by
      simp_rw [hc]
      unfold fourierChar pairing
      fun_prop
    have hr : Continuous (fun x => v x i) := Complex.continuous_re.comp cont
    exact (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).2
      ((hr.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  negChar {d : ℕ} (k : Fin d → ℤ) (x) :
      starRingEnd ℂ (fourierChar k x) = fourierChar (-k) x := by
    unfold fourierChar pairing
    rw [← Complex.exp_conj]
    simp [Finset.sum_neg_distrib]
  negCoeff {d : ℕ} {ι : Type} (v : TorusFun d ι) (k) (i) :
      starRingEnd ℂ (fourierCoeff v k i) = fourierCoeff v (-k) i := by
    unfold fourierCoeff
    rw [map_mul, ← integral_conj]
    simp only [Complex.conj_ofReal, map_mul, negChar]
  negBox (N : ℕ) (k : Fin d → ℤ) : -k ∈ freqBox d N ↔ k ∈ freqBox d N := by
    classical
    simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
    constructor <;> intro h j <;> specialize h j <;> omega
  projExpansion {I : Type} (M : ℕ) (v : TorusFun d I) (x) (i) :
      (fourierProj M v x i : ℂ) = ∑ k ∈ freqBox d M, fourierCoeff v k i * fourierChar k x := by
    classical
    let z := ∑ k ∈ freqBox d M, fourierCoeff v k i * fourierChar k x
    have hz : starRingEnd ℂ z = z := by
      dsimp only [z]
      simp only [map_sum, map_mul, negCoeff, negChar]
      exact Finset.sum_nbij' (fun k => -k) (fun k => -k)
        (fun k hk => (negBox M k).2 hk) (fun k hk => (negBox M k).2 hk)
        (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun _ _ => rfl)
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hz
    change (z.re : ℂ) = z
    simp [hr]
  coeffStability (N : ℕ) {ι : Type} (u v : TorusFun d ι) (k) (i : ι) (δ : ℝ)
        (hb : ∀ j, |u (gridPoint N j) i-v (gridPoint N j) i| ≤ δ) :
        ‖dft N u k i - dft N v k i‖ ≤ δ := by
    classical
    clear * - N u v k i δ hb
    have charNorm (k : Fin d → ℤ) (x) : ‖fourierChar k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [dft, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub]
    have hq : 0 < (2*(N : ℝ)+1)^d := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq)]
    apply (inv_mul_le_iff₀ hq).2
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin d → Fin (2*N+1), δ := Finset.sum_le_sum fun j _ => by
        simpa only [norm_mul, charNorm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] using hb j
      _ = _ := by simp [Fintype.card_fun]
  fitRidges (N : ℕ) (S : Set (↥(freqBox d N) → ιa → ℂ)) (hS : IsCompact S)
      (model : (↥(freqBox d N) → ιa → ℂ) → TorusFun d ιu)
      (hcont : ∀ i, Continuous (fun z : (↥(freqBox d N) → ιa → ℂ) × (Fin d → ℝ) => model z.1 z.2 i))
      (r : ℝ) (hr : 0 < r) (ridgeDensity : UniversalApproximation.Leshno.DenselyApproximates σ) :
      let V := ↥(freqBox d N) → ιa → ℂ
      let X := Fin d → ℝ
      ∃ (H : ℕ) (q : Fin H → (V × X →L[ℝ] ℝ)) (b : Fin H → ℝ)
        (c : Matrix ιu (Fin H) ℝ), ∀ a ∈ S, ∀ x ∈ torusBox d, ∀ i,
          |model a x i -
            ∑ j, c i j * σ (q j ((fun k l => a k l * fourierChar k.val x),x) + b j)| < r := by
    classical
    clear * - σ N S hS model hcont r hr ridgeDensity
    let V := ↥(freqBox d N) → ιa → ℂ
    let X := Fin d → ℝ
    let C := S
    let e := @toEuclidean (V × X) _ _ _ _ _ _ _
    let rot (z : V × X) : V × X := ((fun k i => z.1 k i * fourierChar k.val z.2),z.2)
    let unrot (z : V × X) : V := fun k i => z.1 k i / fourierChar k.val z.2
    have hchar (k : Fin d → ℤ) : Continuous (fourierChar k) := by unfold fourierChar pairing; fun_prop
    have hnz (k : Fin d → ℤ) (x : X) : fourierChar k x ≠ 0 := Complex.exp_ne_zero _
    have coord (k : ↥(freqBox d N)) (i : ιa) : Continuous (fun z : V × X => z.1 k i) := by fun_prop
    have hrot : Continuous rot := by
      apply Continuous.prodMk _ continuous_snd
      exact continuous_pi fun k => continuous_pi fun i =>
        (coord k i).mul ((hchar k.val).comp continuous_snd)
    have hunrot : Continuous unrot := continuous_pi fun k => continuous_pi fun i =>
      (coord k i).div ((hchar k.val).comp continuous_snd) (fun z => hnz _ _)
    have hundo (z : V × X) : unrot (rot z) = z.1 := by
      funext k i
      exact mul_div_cancel_right₀ _ (hnz _ _)
    let D := (fun z => e (rot z)) '' (C ×ˢ torusBox d)
    have hD : IsCompact D := (hS.prod isCompact_Icc).image (e.continuous.comp hrot)
    let f (i : ιu) : C(↥D,ℝ) := ⟨fun z => model (unrot (e.symm z.val)) (e.symm z.val).2 i,
      (hcont i).comp ((hunrot.prodMk continuous_snd).comp (e.symm.continuous.comp continuous_subtype_val))⟩
    choose g hg he using fun i => ridgeDensity D hD (f i) hr
    choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hg i)
    let S := Finset.univ.biUnion (fun i => (c i).support)
    let en := (Fintype.equivFin (↥S)).symm
    let wb (j : Fin (Fintype.card (↥S))) := (en j).val
    let q (j : Fin (Fintype.card (↥S))) := (innerSL ℝ (wb j).1).comp e.toContinuousLinearMap
    refine ⟨_, q, fun j => (wb j).2, fun i j => c i (wb j), ?_⟩
    intro a ha x hx i
    let y : V × X := (a,x)
    let z : D := ⟨e (rot y),⟨y,⟨ha,hx⟩,rfl⟩⟩
    have hfz : f i z = model a x i := by
      change model (unrot (e.symm (e (rot y)))) (e.symm (e (rot y))).2 i = _
      rw [e.symm_apply_apply,hundo]
    have hgval : (∑ j, c i (wb j) * σ (q j (rot y) + (wb j).2)) = g i z := by
      rw [← hc i]
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        UniversalApproximation.Leshno.genFun]
      calc
        _ = ∑ j ∈ S, c i j * σ (inner ℝ j.1 z.val + j.2) := by
          rw [← Finset.sum_attach S]
          exact en.sum_comp (fun j => c i j.val * σ (inner ℝ j.val.1 z.val + j.val.2))
        _ = _ := by
          symm
          apply Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))
          intro j _ hj
          simp [(Finsupp.notMem_support_iff.mp hj)]
    simpa only [hfz, ← hgval] using he i z
  sampledRidges (N H D : ℕ) (hND : N ≤ D) (hDpos : 0 < D)
      (q : Fin H → (((↥(freqBox d N) → ιa → ℂ) × (Fin d → ℝ)) →L[ℝ] ℝ))
      (b : Fin H → ℝ) (c : Matrix ιu (Fin H) ℝ) :
      ∃ C : PsiFNO d ιa ιu, (∀ a (node : Fin d → Fin (2*D+1)) i, let x := gridPoint D node; C.eval σ a x i =
        ∑ j, c i j * σ (q j ((fun (k : ↥(freqBox d N)) l => dft D a k.val l * fourierChar k.val x),x) + b j)) ∧ ∀ a, IsTrigPoly D (C.eval σ a) := by
    classical
    clear * - σ N H D hND hDpos q b c gridFacts gridTools evalPoly evalInterpPoly
    obtain ⟨_,_,nodeInterp⟩ := gridFacts d
    let V := ↥(freqBox d N) → ιa → ℂ
    let E (k : ↥(freqBox d N)) (l : ιa) (w : ℂ) : V × (Fin d → ℝ) :=
      ((fun u v => if u = k then (if v = l then w else 0) else 0),0)
    have expand (v : V) (x : Fin d → ℝ) : (v,x) =
        (∑ k, ∑ l, E k l (v k l)) + (0,x) := by
      apply Prod.ext
      · funext k l
        change v k l = ((∑ k, ∑ l, E k l (v k l)).1 + (0 : ↥(freqBox d N) → ιa → ℂ)) k l
        simp only [Prod.fst_sum, add_zero]
        change v k l = (∑ u, ∑ t, (fun j i => if j = u then (if i = t then v u t else 0) else 0 : ↥(freqBox d N) → ιa → ℂ)) k l
        simp only [Finset.sum_apply]
        rw [Fintype.sum_eq_single k]
        · simp only [if_true]
          simp
        · intro j hj
          simp [Ne.symm hj]
      · simp [E,Prod.snd_sum]
    let p (j : Fin H) (k : ↥(freqBox d N)) (l : ιa) : ℂ :=
      ⟨q j (E k l 1), -q j (E k l Complex.I)⟩
    have hE (k l) (w : ℂ) : E k l w = w.re • E k l 1 + w.im • E k l Complex.I := by
      apply Prod.ext
      · funext u v
        change (if u = k then (if v = l then w else 0) else 0) =
          w.re • (if u = k then (if v = l then (1:ℂ) else 0) else 0) +
          w.im • (if u = k then (if v = l then Complex.I else 0) else 0)
        by_cases h₁ : u = k <;> by_cases h₂ : v = l <;>
          simp [h₁,h₂,Complex.real_smul,Complex.re_add_im]
      · simp [E]
    have dot (j) (v : V) (x : Fin d → ℝ) :
        q j (v,x) = (∑ k, ∑ l, (p j k l * v k l).re) + q j (0,x) := by
      rw [expand v x,map_add,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [hE k l (v k l),map_add,map_smul,map_smul]
      simp [p,Complex.mul_re,smul_eq_mul,mul_comm]
    let Idx := ιa ⊕ Fin H
    let e := Fintype.equivFin Idx
    let B (x : Fin d → ℝ) (t : Idx) := Sum.elim (fun _ => 0) (fun j => q j (0,x) + b j) t
    have hB (t : Idx) : Continuous (fun x => B x t) := by
      cases t with
      | inl l => exact continuous_const
      | inr j => exact ((q j).continuous.comp (continuous_const.prodMk continuous_id)).add continuous_const
    let R (t : Idx) (l : ιa) : ℝ := t.elim (fun j => if j = l then 1 else 0) (fun _ => 0)
    let Q (i : ιu) (t : Idx) : ℝ := t.elim (fun _ => 0) (c i)
    let P (k : Fin d → ℤ) (u v : Idx) : ℂ := if hk : k ∈ freqBox d N then
      u.elim (fun _ => 0) (fun j => v.elim (p j ⟨k,hk⟩) (fun _ => 0)) else 0
    let A : FNO d ιa ιu := {
      depth := 1, modes := N, lift := Fintype.card Idx,
      W := 0, R := fun t => R (e.symm t), Q := fun i t => Q i (e.symm t)
      P := fun _ k u v => P k (e.symm u) (e.symm v),
      b := fun _ x t => B x (e.symm t),
      b_memL2 := fun _ t => (memLp_two_iff_integrable_sq (hB _).aestronglyMeasurable).2
        (((hB _).pow 2).continuousOn.integrableOn_compact isCompact_Icc) }
    let C : PsiFNO d ιa ιu := ⟨A,D,by omega⟩
    refine ⟨C, ?_, fun a => evalPoly σ C a⟩
    intro a node i
    let x := gridPoint D node
    let v : TorusFun d (Fin A.lift) := fun y => A.R.mulVec (a y)
    have liftEq (y l) : v y (e (.inl l)) = a y l := by
      simp [v,A,R,Matrix.mulVec,dotProduct,ite_mul]
    let w := interp D v
    have coeffEq (k : ↥(freqBox d N)) (l) : fourierCoeff w k.val (e (.inl l)) = dft D a k.val l := by
      have hk := k.property
      have hm : k.val ∈ freqBox d D := by
        simp only [freqBox,Fintype.mem_piFinset,Finset.mem_Icc] at hk ⊢
        intro j
        specialize hk j
        omega
      obtain ⟨_,_,_,_,quad,_⟩ := gridTools d
      rw [quad D w (evalInterpPoly D v) _ _ hm]
      simp only [w,dft,nodeInterp,liftEq]
    let phase (k : ↥(freqBox d N)) (l : ιa) := dft D a k.val l * fourierChar k.val x
    have mult (j) : fourierMultiplier N (A.P 0) w x (e (.inr j)) =
        ∑ k, ∑ l, (p j k l * phase k l).re := by
      unfold fourierMultiplier
      rw [← Finset.sum_attach (freqBox d N)]
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp [A,P,k.property,coeffEq,phase,mul_assoc]
    have layerEq (j) : A.layer σ 0 w x (e (.inr j)) =
        σ (q j (phase,x) + b j) := by
      unfold FNO.layer
      rw [mult,dot]
      congr 1
      simp [A,B,add_comm,add_left_comm]
    change A.Q.mulVec (interp D (A.layer σ 0 w) x) i = _
    rw [show interp D (A.layer σ 0 w) x = A.layer σ 0 w x from funext (nodeInterp D _ node)]
    unfold Matrix.mulVec dotProduct
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [A,Q,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,zero_mul,
      Finset.sum_const_zero,zero_add]
    exact Finset.sum_congr rfl (fun j _ => congrArg (c i j * ·) (layerEq j))
  interpFormula {ι : Type} (v : TorusFun d ι) (N : ℕ) (x) (i) :
      (interp N v x i : ℂ) = ∑ k ∈ freqBox d N, dft N v k i * fourierChar k x := by
    classical
    have negDft {ι : Type} (N : ℕ) (v : TorusFun d ι) (k) (i) :
        starRingEnd ℂ (dft N v k i) = dft N v (-k) i := by
      unfold dft
      simp only [map_mul, map_sum, Complex.conj_ofReal, negChar]
    let z := ∑ k ∈ freqBox d N, dft N v k i * fourierChar k x
    have hz : starRingEnd ℂ z = z := by
      dsimp only [z]
      simp only [map_sum, map_mul, negDft, negChar]
      exact Finset.sum_nbij' (fun k => -k) (fun k => -k)
        (fun k hk => (negBox N k).2 hk) (fun k hk => (negBox N k).2 hk)
        (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun _ _ => rfl)
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hz
    change (z.re : ℂ) = z
    simp [hr]
  evalInterpPoly {I : Type} (D : ℕ) (v : TorusFun d I) : IsTrigPoly D (interp D v) :=
    fun i => ⟨_,fun x => interpFormula v D x i⟩
  evalPoly (σ : ℝ → ℝ) (C : PsiFNO d ιa ιu) (a : TorusFun d ιa) :
      IsTrigPoly C.grid (C.eval σ a) := by
    classical
    have hi (v : TorusFun d (Fin C.lift)) := evalInterpPoly C.grid v
    let init := interp C.grid (fun x => C.R.mulVec (a x))
    let step := fun v l => interp C.grid (C.toFNO.layer σ l v)
    have foldPoly (ls : List (Fin C.depth)) (v) (hv : IsTrigPoly C.grid v) :
        IsTrigPoly C.grid (ls.foldl step v) := by
      induction ls generalizing v with
      | nil => exact hv
      | cons l ls ih => exact ih _ (hi _)
    choose c hc using foldPoly (List.finRange C.depth) init (hi _)
    intro i
    refine ⟨fun k => ∑ j, (C.Q i j : ℂ) * c j k, fun x => ?_⟩
    change (((∑ j, C.Q i j * ((List.finRange C.depth).foldl step init x j)) : ℝ) : ℂ) = _
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, hc, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

end FourierNeuralOperator
