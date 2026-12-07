-- Prove2me | solution 1 for OnlineSaddlePoint.Supplement.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:02:49.414331+00:00
-- url     : https://prove2.me/submissions/4faa4b23-c232-4119-8fa4-b23f14277c8c

import Mathlib
import Definitions.hex_1d.hex_c2.Def_OnlineSaddlePoint_Supplement_restrictedSimplex

open OnlineSaddlePoint
open OnlineSaddlePoint.Supplement

/-- **Lemma 5 (`ℓ₁` distance to the restricted simplex).** Rivera Cardoso, Wang, Xu,
arXiv:1806.08301v3, Lemma 5, p.17: "Let `z* ∈ Δ ⊂ ℝ^d` define `z*_p ≜ arg min_{z∈Δ_θ} ‖z − z*‖₁`, with
`θ ≤ 1/d`. Notice `z*_p` is unique since it is a projection. It holds that `‖z*_p − z*‖₁ ≤ 2θ(d − 1)`."

**Formalization Note.** `Δ = restrictedSimplex d 0` and `Δ_θ = restrictedSimplex d θ` in
`PiLp 1 (fun _ : Fin d => ℝ)` (the `ℓ₁` norm). `θ ≥ 0` is the range `θ ∈ [0, 1/d]` of (10), p.16.
The aside "`z*_p` is unique since it is a projection" is not asserted: `ℓ₁` nearest points need not
be unique, and the bound is stated for every `z*_p ∈ Δ_θ` minimizing `‖z − z*‖₁` over `Δ_θ`. `d − 1`
is computed in `ℝ` (here `d ≥ 1`, since `Δ` is nonempty). -/
theorem solution {d : ℕ} (θ : ℝ) (zstar zp : PiLp 1 (fun _ : Fin d => ℝ))
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / (d : ℝ)) (hz : zstar ∈ restrictedSimplex d 0)
    (hzp : zp ∈ restrictedSimplex d θ ∧ ∀ z ∈ restrictedSimplex d θ, ‖zp - zstar‖ ≤ ‖z - zstar‖) :
    ‖zp - zstar‖ ≤ 2 * θ * ((d : ℝ) - 1) := by
      obtain ⟨hn, hnn⟩ := hz
      rw [PiLp.norm_eq_of_L1] at hn
      have hsum : ∑ i, zstar i = 1 := by
        rw [← hn]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn i)]
      have hd : (1 : ℝ) ≤ d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h; simp at hsum
        · exact_mod_cast h
      have hle1 : ∀ i, zstar i ≤ 1 := by
        intro i; rw [← hsum]
        exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      have hdθ : (d : ℝ) * θ ≤ 1 := by
        rw [le_div_iff₀ (by linarith)] at hθ; linarith
      set z : PiLp 1 (fun _ : Fin d => ℝ) := WithLp.toLp 1 (fun i => θ + (1 - d * θ) * zstar i) with hzdef
      have hzi : ∀ i, z i = θ + (1 - d * θ) * zstar i := fun i => rfl
      have hzmem : z ∈ restrictedSimplex d θ := by
        have hpos : ∀ i, θ ≤ z i := by
          intro i; rw [hzi]; nlinarith [hnn i]
        refine ⟨?_, hpos⟩
        rw [PiLp.norm_eq_of_L1]
        have : ∀ i, ‖z i‖ = θ + (1 - d * θ) * zstar i := by
          intro i; rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hpos i]), hzi]
        simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
        simp
      refine le_trans (hzp.2 z hzmem) ?_
      rw [PiLp.norm_eq_of_L1]
      have key : ∀ i, ‖(z - zstar) i‖ ≤ θ * (1 + ((d : ℝ) - 2) * zstar i) := by
        intro i
        have : (z - zstar) i = θ * (1 - d * zstar i) := by
          simp only [PiLp.sub_apply, hzi]; ring
        rw [this, Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ0]
        apply mul_le_mul_of_nonneg_left _ hθ0
        rw [abs_le]; constructor <;> nlinarith [hnn i, hle1 i]
      refine le_trans (Finset.sum_le_sum fun i _ => key i) ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp; nlinarith
