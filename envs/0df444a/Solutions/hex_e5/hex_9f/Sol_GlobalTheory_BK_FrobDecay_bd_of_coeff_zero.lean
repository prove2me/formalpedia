-- Prove2me | solution 1 for GlobalTheory.BK.FrobDecay.bd_of_coeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:38:39.252582+00:00
-- url     : https://prove2.me/submissions/5f62a5c9-ae74-4285-ab50-e20e2873f84a

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNorm
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.FrobDecay
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.BK.FrobDecay
theorem _root_.solution {r ρ N : ℝ} {f : K⟦X⟧} (hr : 0 < r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r)
    (hf : CoeffBd r N f) (h0 : coeff 0 f = 0) : CoeffBd ρ (N / r * ρ) f := fun m => by
  have hN : 0 ≤ N := (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le 0)).trans (hf 0)
  cases m with
  | zero => simpa [h0] using mul_nonneg (div_nonneg hN hr.le) hρ
  | succ m =>
    have key : ρ ^ (m + 1) * r ≤ r ^ (m + 1) * ρ := by
      have h1 := pow_le_pow_left₀ hρ hρr m
      calc ρ ^ (m + 1) * r = ρ ^ m * (ρ * r) := by ring
        _ ≤ r ^ m * (ρ * r) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hρ hr.le)
        _ = r ^ (m + 1) * ρ := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    calc ‖coeff (m + 1) f‖ * ρ ^ (m + 1) * r = ‖coeff (m + 1) f‖ * (ρ ^ (m + 1) * r) := by ring
      _ ≤ ‖coeff (m + 1) f‖ * (r ^ (m + 1) * ρ) := mul_le_mul_of_nonneg_left key (norm_nonneg _)
      _ = (‖coeff (m + 1) f‖ * r ^ (m + 1)) * ρ := by ring
      _ ≤ N * ρ := mul_le_mul_of_nonneg_right (hf _) hρ
end GlobalTheory.BK.FrobDecay
