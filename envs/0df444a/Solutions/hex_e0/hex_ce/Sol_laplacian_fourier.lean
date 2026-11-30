-- Prove2me | solution 1 for laplacian_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:45.097745+00:00
-- url     : https://prove2.me/submissions/3f546c10-5551-46b0-9976-fd858accff37

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_7a.hex_c6.Thm_fourier_lincomb

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {H : ℂ → ℂ} (hHm : AEStronglyMeasurable H)
    (hint : ∀ n : ℕ, n ≤ 2 → Integrable fun ξ => ‖ξ‖ ^ n * ‖H ξ‖) (z : ℂ) :
    Laplacian.laplacian (𝓕 H : ℂ → ℂ) z = 𝓕 (fun ξ => ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * H ξ) z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only
  rw [Real.iteratedFDeriv_fourier (N := 2) (fun n hn => hint n (by exact_mod_cast hn)) hHm
    (n := 2) (by norm_num)]
  have hI := VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hint 2 le_rfl) hHm
  rw [Real.fourier_continuousMultilinearMap_apply hI, Real.fourier_continuousMultilinearMap_apply hI]
  have e : ∀ m : ℂ, (fun x => VectorFourier.fourierPowSMulRight (innerSL ℝ) H x 2 ![m, m]) =
      fun ξ => ((-(2 * π * I)) ^ 2 * ((⟪ξ, m⟫_ℝ : ℝ) : ℂ) ^ 2) * H ξ := by
    intro m; funext ξ
    rw [VectorFourier.fourierPowSMulRight_apply]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Complex.real_smul]
    rw [show ((innerSL ℝ) ξ) m = ⟪ξ, m⟫_ℝ from rfl]
    push_cast; ring
  have hm : ∀ m : ℂ, ‖m‖ = 1 →
      Integrable fun ξ => ((-(2 * π * I)) ^ 2 * ((⟪ξ, m⟫_ℝ : ℝ) : ℂ) ^ 2) * H ξ := by
    intro m hm1
    refine ((hint 2 le_rfl).const_mul (4 * π ^ 2)).mono' (by fun_prop)
      (Eventually.of_forall fun ξ => ?_)
    have h2 : |⟪ξ, m⟫_ℝ| ≤ ‖ξ‖ := by
      have := abs_real_inner_le_norm ξ m; rwa [hm1, mul_one] at this
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, Complex.norm_ofNat, abs_of_pos Real.pi_pos, sq_abs]
    have : ⟪ξ, m⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc (2 * π) ^ 2 * ⟪ξ, m⟫_ℝ ^ 2 * ‖H ξ‖ ≤ (2 * π) ^ 2 * ‖ξ‖ ^ 2 * ‖H ξ‖ := by gcongr
      _ = 4 * π ^ 2 * (‖ξ‖ ^ 2 * ‖H ξ‖) := by ring
  rw [e, e]
  have := fourier_lincomb (hm 1 (by simp)) (hm I (by simp)) 1 1 z
  rw [one_mul, one_mul] at this
  rw [← this]
  refine congrArg (fun f : ℂ → ℂ => 𝓕 f z) (funext fun ξ => ?_)
  have h1 : ⟪ξ, (1 : ℂ)⟫_ℝ = ξ.re := by simp [Complex.inner]
  have h2 : ⟪ξ, I⟫_ℝ = ξ.im := by simp [Complex.inner]
  have h3 : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h2, h3]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring
