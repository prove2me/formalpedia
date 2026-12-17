-- Prove2me | solution 1 for MindUploadingTheory.mut29_exact_bounded_actuator_reachability
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T05:05:28.421866+00:00
-- url     : https://prove2.me/submissions/4578b17f-51c9-4d13-bc44-6366fdaf768e

import Definitions.hex_b0.hex_a5.Def_MUT_ControlViability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
open scoped BigOperators
open Set Filter

open MindUploadingTheory

theorem solution (v T b g : ℝ) (hv : 0 ≤ v) (hT : 0 ≤ T) :
    b ∈ MUT_ReachAt (MUT_BoundedActuator v) {g} T ↔ |g-b| ≤ v*T := by
  constructor
  · -- necessity: mean value inequality
    rintro ⟨-, u, x, hx0, ⟨-, -, hder⟩, hxT⟩
    have hxT' : x T = g := hxT
    have bound : ∀ t ∈ Ico (0:ℝ) T, ‖(u t).val‖ ≤ v := fun t _ => by
      simpa [Real.norm_eq_abs] using (u t).property
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := x)
      (f' := fun t => (u t).val) (C := v) (a := 0) (b := T)
      (fun t ht => hder t ht) bound T ⟨hT, le_rfl⟩
    rw [hxT', hx0, Real.norm_eq_abs, sub_zero] at h
    exact h
  · -- sufficiency: constant control
    intro h
    refine ⟨hT, ?_⟩
    rcases hT.eq_or_lt with hT0 | hTpos
    · -- T = 0
      subst hT0
      have hgb : g = b := by
        have : |g - b| ≤ 0 := by simpa using h
        have := abs_nonpos_iff.mp this
        linarith
      refine ⟨fun _ => ⟨0, by simpa using hv⟩, fun _ => b, rfl,
        ⟨continuousOn_const, continuousOn_const, ?_⟩, ?_⟩
      · intro t _
        simpa [MUT_BoundedActuator] using (hasDerivWithinAt_const t (Icc (0:ℝ) 0) b)
      · simp [hgb]
    · -- T > 0
      set c : ℝ := (g - b) / T with hc
      have hcv : |c| ≤ v := by
        rw [hc, abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos]
        exact h
      refine ⟨fun _ => ⟨c, hcv⟩, fun t => b + c * t, by simp,
        ⟨continuousOn_const, by fun_prop, ?_⟩, ?_⟩
      · intro t _
        have : HasDerivAt (fun t : ℝ => b + c * t) c t := by
          simpa using ((hasDerivAt_id t).const_mul c).const_add b
        simpa [MUT_BoundedActuator] using this.hasDerivWithinAt
      · show b + c * T = g
        rw [hc]; field_simp; ring
