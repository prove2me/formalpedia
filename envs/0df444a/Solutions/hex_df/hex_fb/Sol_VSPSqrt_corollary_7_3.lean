-- Prove2me | solution 1 for VSPSqrt.corollary_7_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:36:28.038031+00:00
-- url     : https://prove2.me/submissions/eac97318-a682-487e-9a03-1ab12817afd4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk
import Theorems.hex_c9.hex_1d.Thm_VSPSqrt_proposition_7_1

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Cor73Aux

/-- The monomial `∏_j (Y_{idx j} + i Z_{idx j})`. -/
noncomputable def mono {N r : ℕ} (idx : Fin r → Fin N) (q : Vec N × Vec N) : ℂ :=
  ∏ j, ((q.1 (idx j) : ℂ) + I * (q.2 (idx j) : ℂ))

lemma continuous_mono {N r : ℕ} (idx : Fin r → Fin N) : Continuous (mono idx) := by
  unfold mono
  refine continuous_finsetProd _ fun j _ => ?_
  have h1 : Continuous fun q : Vec N × Vec N => q.1 (idx j) :=
    ((PiLp.continuous_apply 2 _ (idx j)).comp continuous_fst)
  have h2 : Continuous fun q : Vec N × Vec N => q.2 (idx j) :=
    ((PiLp.continuous_apply 2 _ (idx j)).comp continuous_snd)
  exact (continuous_ofReal.comp h1).add (continuous_const.mul (continuous_ofReal.comp h2))

lemma cTensorEval_eq {N r : ℕ} (x : (Fin r → Fin N) → ℂ) (q : Vec N × Vec N) :
    cTensorEval x q.1 q.2 = ∑ idx, x idx * mono idx q := rfl

end VSPSqrt.Cor73Aux

open VSPSqrt VSPSqrt.Cor73Aux in
theorem solution (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hφ : IsBulkDensity N φ σ) (r : ℕ) (hr : 1 ≤ r) :
    hsNorm (wick N r φ : Tensor ℂ r (fun _ => N)) ≤
      Rconst ^ r * (r : ℝ) ^ ((r : ℝ) / 2) * (σ + 2 * (r : ℝ) ^ 2 + r) ^ ((r : ℝ) / 4) := by
  classical
  set B : ℝ := Rconst ^ r * (r : ℝ) ^ ((r : ℝ) / 2) * (σ + 2 * (r : ℝ) ^ 2 + r) ^ ((r : ℝ) / 4)
    with hB
  have hR : 0 ≤ Rconst := by unfold Rconst B1; norm_num
  have hB0 : 0 ≤ B := by positivity
  have hθ := (proposition_7_1 N φ σ hσ hφ).2 r hr
  set μ := bulkPair N φ with hμ
  -- every admissible test tensor has `‖a_x‖_{L^1} ≤ B`
  have hL1 : ∀ x : (Fin r → Fin N) → ℂ, ∑ idx, ‖x idx‖ ^ 2 ≤ 1 →
      ∫⁻ q, ‖cTensorEval x q.1 q.2‖ₑ ∂μ ≤ ENNReal.ofReal B := by
    intro x hx
    have h := (le_iSup₂ (f := fun (x : (Fin r → Fin N) → ℂ) (_ : ∑ idx, ‖x idx‖ ^ 2 ≤ 1) =>
      eLpNorm (fun q : Vec N × Vec N => cTensorEval x q.1 q.2) (ENNReal.ofReal 1) μ) x hx).trans hθ
    rwa [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm] at h
  -- every monomial is integrable (test against a basis tensor)
  have hint : ∀ idx : Fin r → Fin N, Integrable (mono idx) μ := by
    intro idx
    have hx : ∑ i, ‖(Pi.single idx (1 : ℂ) : (Fin r → Fin N) → ℂ) i‖ ^ 2 ≤ 1 := by
      rw [Finset.sum_eq_single idx (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have h := hL1 _ hx
    have heq : ∀ q : Vec N × Vec N,
        cTensorEval (Pi.single idx (1 : ℂ) : (Fin r → Fin N) → ℂ) q.1 q.2 = mono idx q := by
      intro q
      rw [cTensorEval_eq, Finset.sum_eq_single idx (fun b _ hb => by simp [hb])
        (by simp)]
      simp
    simp only [heq] at h
    exact ⟨(continuous_mono idx).aestronglyMeasurable, lt_of_le_of_lt h ENNReal.ofReal_lt_top⟩
  -- the integral of `a_x` is the pairing `⟨x, M_r⟩`
  have hpair : ∀ x : (Fin r → Fin N) → ℂ,
      ∫ q, cTensorEval x q.1 q.2 ∂μ = ∑ idx, x idx * wick N r φ idx := by
    intro x
    simp only [cTensorEval_eq]
    rw [integral_finsetSum _ fun idx _ => (hint idx).const_mul (x idx)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [integral_const_mul]; rfl
  -- hence `‖⟨x, M_r⟩‖ ≤ B` for admissible `x`
  have hbound : ∀ x : (Fin r → Fin N) → ℂ, ∑ idx, ‖x idx‖ ^ 2 ≤ 1 →
      ‖∑ idx, x idx * wick N r φ idx‖ ≤ B := by
    intro x hx
    rw [← hpair]
    have h0 : ‖∫ q, cTensorEval x q.1 q.2 ∂μ‖ₑ ≤ ∫⁻ q, ‖cTensorEval x q.1 q.2‖ₑ ∂μ :=
      enorm_integral_le_lintegral_enorm (μ := μ) (fun q : Vec N × Vec N => cTensorEval x q.1 q.2)
    have h := h0.trans (hL1 x hx)
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff hB0).mp h
  -- choose `x = conj(M_r) / ‖M_r‖_HS`
  set M := wick N r φ with hM
  set S := ∑ idx, ‖M idx‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hh : hsNorm (M : Tensor ℂ r (fun _ => N)) = Real.sqrt S := rfl
  rw [hh]
  rcases hS0.eq_or_lt with hSz | hSpos
  · rw [← hSz, Real.sqrt_zero]; exact hB0
  set h := Real.sqrt S with hhdef
  have hpos : 0 < h := Real.sqrt_pos.mpr hSpos
  have hsq : h ^ 2 = S := Real.sq_sqrt hS0
  set x : (Fin r → Fin N) → ℂ := fun idx => (starRingEnd ℂ) (M idx) / (h : ℂ) with hx
  have hxn : ∑ idx, ‖x idx‖ ^ 2 ≤ 1 := by
    have : ∑ idx, ‖x idx‖ ^ 2 = S / h ^ 2 := by
      rw [hS, Finset.sum_div]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [hx]; simp only
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_pow]
    rw [this, hsq, div_self hSpos.ne']
  have hval : ∑ idx, x idx * M idx = (h : ℂ) := by
    have : ∑ idx, x idx * M idx = ((S / h : ℝ) : ℂ) := by
      rw [hS, Finset.sum_div]; push_cast
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [hx]; simp only
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast
      ring
    rw [this, ← hsq, pow_two, mul_div_assoc, div_self hpos.ne', mul_one]
  have := hbound x hxn
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hpos.le] at this
  exact this
