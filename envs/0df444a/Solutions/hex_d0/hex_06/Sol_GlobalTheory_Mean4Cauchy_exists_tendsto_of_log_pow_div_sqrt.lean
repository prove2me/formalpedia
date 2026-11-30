-- Prove2me | solution 1 for GlobalTheory.Mean4Cauchy.exists_tendsto_of_log_pow_div_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:29:03.994854+00:00
-- url     : https://prove2.me/submissions/37bf8ca6-79a3-428e-8bcf-668ed1ccb857

import Mathlib
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CauchyLogSqrtTendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.Mean4Cauchy
namespace GlobalTheory.Mean4Cauchy
theorem _root_.solution :
    ∀ (F : ℝ → ℝ) (C R₀ : ℝ) (d : ℕ),
      (∀ R R' : ℝ, R₀ ≤ R → R ≤ R' → |F R - F R'| ≤ C * Real.log R ^ d / Real.sqrt R) →
      ∃ L, Tendsto F atTop (𝓝 L) := by
  intro F C R₀ d h
  have h0 : Tendsto (fun R : ℝ => Real.log R ^ d / Real.sqrt R) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (s := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
    refine h1.congr (fun x => ?_)
    rw [Real.rpow_natCast, Real.sqrt_eq_rpow]
  have h2 : Tendsto (fun R : ℝ => C * Real.log R ^ d / Real.sqrt R) atTop (𝓝 0) := by
    have := h0.const_mul C
    simpa [mul_div_assoc] using this
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  have h3 : ∀ᶠ R in atTop, C * Real.log R ^ d / Real.sqrt R < ε / 2 :=
    h2.eventually (gt_mem_nhds (by linarith))
  obtain ⟨R, hR1, hR2⟩ := (h3.and (eventually_ge_atTop R₀)).exists
  refine ⟨F '' Set.Ici R, image_mem_map (Ici_mem_atTop R), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have a := h R x hR2 hx
  have b := h R y hR2 hy
  rw [Real.dist_eq]
  have := abs_sub_le (F x) (F R) (F y)
  rw [abs_sub_comm (F x) (F R)] at this
  linarith
end GlobalTheory.Mean4Cauchy
