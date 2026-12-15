-- Prove2me | solution 1 for Young.Hybrid.two_norm_fam_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:23.995473+00:00
-- url     : https://prove2.me/submissions/2be08295-5257-42a2-8988-e399d65c04aa

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_e4.hex_3a.Thm_Young_Hybrid_dyadic_subset
import Theorems.hex_54.hex_9a.Thm_Young_Hybrid_mul_fam
import Mathlib

/-!
# Duality for Young's quadratic form

`Δ(Q, k, T, N)` is also the norm of the dual form (Young's (1.4)):
`∑_{(a,b)} |∑_{q,χ,θ} ∫ β_{q,χ,θ}(t) λ_{χθ,t}(a,b) dt|² ≤ Δ ∑_{q,χ,θ} ∫ |β_{q,χ,θ}|²`.
We take `β` continuous in `t`, which is enough for both directions
(`dualBound_of_youngBound`, `youngBound_of_dualBound`).
-/

open Finset MeasureTheory

namespace Young.Hybrid



section fam

variable {Qs : Finset ℕ} {k : ℕ}

theorem fam_le {f g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (h : ∀ q χ θ, f q χ θ ≤ g q χ θ) : fam Qs k f ≤ fam Qs k g := by
  unfold fam
  exact sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ sum_le_sum fun θ _ ↦ h q χ θ



theorem fam_add {M : Type*} [AddCommMonoid M]
    (f g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → M) :
    fam Qs k (fun q χ θ ↦ f q χ θ + g q χ θ) = fam Qs k f + fam Qs k g := by
  unfold fam; simp only [sum_add_distrib]



theorem fam_mul {R : Type*} [NonUnitalNonAssocSemiring R] (c : R)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → R) :
    fam Qs k f * c = fam Qs k (fun q χ θ ↦ f q χ θ * c) := by
  unfold fam; simp only [sum_mul]

theorem norm_fam_le (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℂ) :
    ‖fam Qs k f‖ ≤ fam Qs k (fun q χ θ ↦ ‖f q χ θ‖) := by
  unfold fam
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ ↦ ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ ↦ ?_)
  exact norm_sum_le _ _







end fam

theorem integrableOn_dyadic' {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (T : ℝ) : IntegrableOn f (dyadic T) :=
  hf.integrableOn_Icc.mono_set (dyadic_subset T)









variable {k : ℕ}

























/-- `2|uv| ≤ c|u|² + |v|²/c`. -/
theorem two_mul_le_amgm {c u v : ℝ} (hc : 0 < c) : 2 * (u * v) ≤ c * u ^ 2 + v ^ 2 / c := by
  have : 0 ≤ (c * u - v) ^ 2 / c := by positivity
  have e : (c * u - v) ^ 2 / c = c * u ^ 2 + v ^ 2 / c - 2 * (u * v) := by
    field_simp; ring
  linarith





variable {Qs : Finset ℕ} {T N D : ℝ} {Λ : Kern k}





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ}

/-- Cauchy–Schwarz in the form `2|∑∫ β S| ≤ c ∑∫|β|² + (1/c) ∑∫|S|²`. -/
theorem solution (Qs : Finset ℕ) (T : ℝ) (β S : Coef k)
    (hβ : ∀ q χ θ, Continuous (β q χ θ)) (hS : ∀ q χ θ, Continuous (S q χ θ)) {c : ℝ}
    (hc : 0 < c) :
    2 * ‖fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, β q χ θ t * S q χ θ t)‖ ≤
      c * fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖β q χ θ t‖ ^ 2) +
        fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖S q χ θ t‖ ^ 2) / c := by
  rw [mul_fam, div_eq_mul_inv, fam_mul, ← fam_add]
  refine (mul_le_mul_of_nonneg_left (norm_fam_le _) (by norm_num)).trans ?_
  rw [mul_fam]
  refine fam_le fun q χ θ ↦ ?_
  have i1 := integrableOn_dyadic'
    (show Continuous fun t ↦ ‖β q χ θ t‖ ^ 2 from (hβ q χ θ).norm.pow 2) T
  have i2 := integrableOn_dyadic'
    (show Continuous fun t ↦ ‖S q χ θ t‖ ^ 2 from (hS q χ θ).norm.pow 2) T
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const, ← integral_add
    (i1.const_mul _) (i2.mul_const _)]
  refine integral_mono (((hβ q χ θ).mul (hS q χ θ)).norm.integrableOn_Icc.mono_set
    (dyadic_subset T) |>.const_mul _) ((i1.const_mul _).add (i2.mul_const _)) fun t ↦ ?_
  simp only [norm_mul]
  have := two_mul_le_amgm (u := ‖β q χ θ t‖) (v := ‖S q χ θ t‖) hc
  rw [div_eq_mul_inv] at this
  exact this
