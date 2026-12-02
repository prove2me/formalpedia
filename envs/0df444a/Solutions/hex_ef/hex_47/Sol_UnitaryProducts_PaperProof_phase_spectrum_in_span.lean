-- Prove2me | solution 1 for UnitaryProducts.PaperProof.phase_spectrum_in_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:29.714287+00:00
-- url     : https://prove2.me/submissions/b5aca0ff-ebff-455d-854a-ce3348865a9e

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
public import Theorems.hex_5d.hex_ea.Thm_UnitaryProducts_PaperProof_periodic_phase_spectrum
public import Theorems.hex_b9.hex_e9.Thm_UnitaryProducts_PaperProof_spectral_span_le
public import Theorems.hex_ee.hex_6a.Thm_UnitaryProducts_Prose_isGreatest_spectralTop
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) {w θ : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ i j, |hH.eigenvalues i - hH.eigenvalues j| ≤ w)
    (hθ : θ ∈ Icc (spectralBottom H) ((-spectralBottom (-H)))) :
    Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ (evol H 1) ↔ θ ∈ spectrum ℝ H := by
  rw [periodic_phase_spectrum hH]
  constructor
  · rintro ⟨x, hx, n, he⟩
    have hxlo := (isLeast_spectralBottom hH).2 hx
    have hxhi := (isGreatest_spectralTop hH).2 hx
    have hspan := spectral_span_le hH hwidth
    by_cases hn : n = 0
    · rw [he]
      simpa only [hn, Int.cast_zero, zero_mul, add_zero] using hx
    · rcases lt_or_gt_of_ne hn with hn | hn
      · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        have hp := mul_le_mul_of_nonneg_right hn' two_pi_pos.le
        exfalso
        linarith [hθ.1]
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have hp := mul_le_mul_of_nonneg_right hn' two_pi_pos.le
        exfalso
        linarith [hθ.2]
  · intro h
    exact ⟨θ, h, 0, by simp⟩
end UnitaryProducts.PaperProof
