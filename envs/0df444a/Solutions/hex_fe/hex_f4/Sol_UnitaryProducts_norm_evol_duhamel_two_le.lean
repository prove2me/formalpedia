-- Prove2me | solution 1 for UnitaryProducts.norm_evol_duhamel_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:50.346165+00:00
-- url     : https://prove2.me/submissions/b339e34b-a105-425c-b06b-827855a005d5

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Theorems.hex_25.hex_2a.Thm_UnitaryProducts_evol_sub_evol
public import Theorems.hex_15.hex_7a.Thm_UnitaryProducts_evol_mul_phiSeries_eq
public import Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol
public import Theorems.hex_e4.hex_db.Thm_UnitaryProducts_norm_evol_le
public import Theorems.hex_55.hex_4e.Thm_UnitaryProducts_norm_intervalIntegral_le


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] {A B : 𝕄} {Q : ℝ} (hB : B.IsHermitian)
    (hQ : ∀ v ∈ Icc (0 : ℝ) 1, ‖evol A v - evol B v‖ ≤ Q) :
    ‖evol A 1 - evol B 1 + I • (evol B 1 * phiSeries (I • adL B) (A - B))‖ ≤ Q * ‖A - B‖ := by
  have hAB := evol_sub_evol A B
  have hBB := evol_mul_phiSeries_eq B (A - B)
  have hint (C : 𝕄) : IntervalIntegrable (fun u : ℝ ↦ evol C (1 - u) * (A - B) * evol B u)
      volume 0 1 :=
    ((((continuous_evol C).comp (continuous_const.sub continuous_id))).mul
      continuous_const).mul (continuous_evol B) |>.intervalIntegrable 0 1
  have hkey : evol A 1 - evol B 1 + I • (evol B 1 * phiSeries (I • adL B) (A - B))
      = -I • ∫ u in (0:ℝ)..1,
          (evol A (1 - u) - evol B (1 - u)) * (A - B) * evol B u := by
    rw [hAB, hBB, show (∫ u in (0:ℝ)..1, (evol A (1 - u) - evol B (1 - u)) * (A - B) * evol B u)
        = (∫ u in (0:ℝ)..1, evol A (1 - u) * (A - B) * evol B u)
          - ∫ u in (0:ℝ)..1, evol B (1 - u) * (A - B) * evol B u by
      rw [← intervalIntegral.integral_sub (hint A) (hint B)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp [sub_mul]]
    module
  rw [hkey, norm_smul]
  simp only [norm_neg, Complex.norm_I, one_mul]
  have hQ0 : 0 ≤ Q := le_trans (norm_nonneg _) (hQ 0 ⟨le_rfl, zero_le_one⟩)
  have hb : ‖∫ u in (0:ℝ)..1, (evol A (1 - u) - evol B (1 - u)) * (A - B) * evol B u‖
      ≤ (Q * ‖A - B‖) * (1 - 0) := by
    refine norm_intervalIntegral_le zero_le_one fun u hu ↦ ?_
    have hu' : (1 - u) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    calc ‖(evol A (1 - u) - evol B (1 - u)) * (A - B) * evol B u‖
        ≤ ‖evol A (1 - u) - evol B (1 - u)‖ * ‖A - B‖ * ‖evol B u‖ := norm_mul₃_le
      _ ≤ Q * ‖A - B‖ * 1 := by gcongr; exacts [hQ _ hu', norm_evol_le hB u]
      _ = Q * ‖A - B‖ := mul_one _
  simpa using hb
end UnitaryProducts
