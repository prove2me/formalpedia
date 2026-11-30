-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.marginal_contraction_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:30:57.061145+00:00
-- url     : https://prove2.me/submissions/a8f24984-c877-4495-9dc7-16a0e000ccd5

import Mathlib
import Theorems.hex_90.hex_94.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_exact_kernel
import Theorems.hex_0c.hex_a7.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction_exact
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      ∀ T₀, IsTree G r T₀ → ∀ e,
        (∀ t : ℕ, |∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e - x e|
          ≤ (2 : ℝ)⁻¹ ^ t) ∧
        Filter.Tendsto (fun t : ℕ =>
          ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e)
          Filter.atTop (nhds (x e)) := by
  obtain ⟨κ, hκT, hκE⟩ := marginal_contraction_exact_kernel G r x hx
  refine ⟨κ, hκT, fun T₀ hT₀ e => ?_⟩
  have hxe := ((arborescence_polytope_valid G r x hx).1 e)
  have hform : ∀ t : ℕ, ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e
      = x e + (2 : ℝ)⁻¹ ^ t * (incidence T₀ e - x e) := by
    intro t
    rw [(iterated_marginal_contraction_exact G r x κ hκT hκE T₀ hT₀ t).2 e]
    ring
  have hinc : 0 ≤ incidence T₀ e ∧ incidence T₀ e ≤ 1 := by
    unfold incidence; split_ifs <;> norm_num
  have hb : |incidence T₀ e - x e| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hxe.1, hxe.2, hinc.1, hinc.2]
  refine ⟨fun t => ?_, ?_⟩
  · rw [hform t, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hb
  · simp_rw [hform]
    have h0 : Filter.Tendsto (fun t : ℕ => (2 : ℝ)⁻¹ ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := (tendsto_const_nhds (x := x e)).add (h0.mul_const (incidence T₀ e - x e))
    simpa using this
