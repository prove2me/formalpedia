-- Prove2me | solution 1 for GroundTheory.Global.rpow_mul_abs_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:48:27.83661+00:00
-- url     : https://prove2.me/submissions/af2928e1-9450-4b3c-8f40-c08d83be911b

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding Metric
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {t σ₀ δ σ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hσ : |σ - σ₀| < δ) :
    t ^ σ * |Real.log t| ≤ (t ^ (σ₀ - 2 * δ) + t ^ (σ₀ + 2 * δ)) / δ := by
  have hσ' := abs_lt.1 hσ
  rcases le_or_gt 1 t with h1 | h1
  · have hlog : |Real.log t| ≤ t ^ δ / δ := by
      rw [abs_of_nonneg (Real.log_nonneg h1)]
      exact Real.log_le_rpow_div ht.le hδ
    have hpow : t ^ σ ≤ t ^ (σ₀ + δ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    calc t ^ σ * |Real.log t| ≤ t ^ (σ₀ + δ) * (t ^ δ / δ) :=
          mul_le_mul hpow hlog (abs_nonneg _) (by positivity)
      _ = t ^ (σ₀ + 2 * δ) / δ := by
          rw [mul_div_assoc', ← Real.rpow_add ht]
          congr 2
          ring
      _ ≤ (t ^ (σ₀ - 2 * δ) + t ^ (σ₀ + 2 * δ)) / δ :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hδ.le
  · have hlog : |Real.log t| ≤ t ^ (-δ) / δ := by
      rw [abs_of_nonpos (Real.log_nonpos ht.le h1.le)]
      have := Real.log_le_rpow_div (inv_nonneg.2 ht.le) hδ
      rwa [Real.log_inv, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at this
    have hpow : t ^ σ ≤ t ^ (σ₀ - δ) :=
      Real.rpow_le_rpow_of_exponent_ge ht h1.le (by linarith)
    calc t ^ σ * |Real.log t| ≤ t ^ (σ₀ - δ) * (t ^ (-δ) / δ) :=
          mul_le_mul hpow hlog (abs_nonneg _) (by positivity)
      _ = t ^ (σ₀ - 2 * δ) / δ := by
          rw [mul_div_assoc', ← Real.rpow_add ht]
          congr 2
          ring
      _ ≤ (t ^ (σ₀ - 2 * δ) + t ^ (σ₀ + 2 * δ)) / δ :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hδ.le
end GroundTheory.Global
