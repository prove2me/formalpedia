-- Prove2me | solution 1 for Tao2026ADMM.cor_beta
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:02:20.845748+00:00
-- url     : https://prove2.me/submissions/80865fb5-aec2-4774-ac5b-00f7bda24d41

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib
open Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ₁ θ₂ : E → ℝ) (γ β : ℝ) (hβ : 0 < β) (x y z : ℕ → E)
    (h : IsADMMOrbit θ₁ θ₂ 1 γ x y z) (hu : HasUniqueUpdates θ₁ θ₂ 1 x y z) :
    IsADMMOrbit (β • θ₁) (β • θ₂) β γ x y (fun k => β • z k) ∧
      HasUniqueUpdates (β • θ₁) (β • θ₂) β x y (fun k => β • z k) := by
  have hx : ∀ (yy zz : E), xObj (β • θ₁) β yy (β • zz) = fun w => β * xObj θ₁ 1 yy zz w := by
    intro yy zz; funext w
    simp only [xObj, Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
    ring
  have hy : ∀ (xx zz : E), yObj (β • θ₂) β xx (β • zz) = fun w => β * yObj θ₂ 1 xx zz w := by
    intro xx zz; funext w
    simp only [yObj, Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
    ring
  have hmin : ∀ (f : E → ℝ) (a : E), IsMinOn (fun w => β * f w) Set.univ a ↔ IsMinOn f Set.univ a := by
    intro f a
    simp only [isMinOn_iff]
    constructor
    · intro H w hw; exact le_of_mul_le_mul_left (H w hw) hβ
    · intro H w hw; exact mul_le_mul_of_nonneg_left (H w hw) hβ.le
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h k
    beta_reduce
    refine ⟨?_, ?_, ?_⟩
    · rw [hx]; exact (hmin _ _).mpr h1
    · rw [hy]; exact (hmin _ _).mpr h2
    · rw [h3, smul_sub, smul_smul]; congr 2; ring
  · obtain ⟨u1, u2⟩ := hu k
    beta_reduce
    refine ⟨fun x' hx' => u1 x' ?_, fun y' hy' => u2 y' ?_⟩
    · rw [hx] at hx'; exact (hmin _ _).mp hx'
    · rw [hy] at hy'; exact (hmin _ _).mp hy'


