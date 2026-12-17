-- Prove2me | Theorems.hex_30.hex_fe.Thm_CortildKetels2026_pgd_tight
-- name    : CortildKetels2026.pgd_tight
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:40:37.616578+00:00
-- url     : https://prove2.me/theorems/30feabb6-0ee1-5599-b805-280be2b0f40e
-- title:
--   Theorem 4.1, tightness: f = -(m/2)x^2, h = ((mu + m)/2)x^2 lie in the class and attain the factor exactly
-- statement:
--   For m >= -mu, |m| <= L and 0 < gamma <= 1/L, the problem f(x) = -(m/2)x^2, h(x) = ((mu + m)/2)x^2 on the real line satisfies every hypothesis of Theorem 4.1 (with inf F = 0), its proximal-gradient step is (1 + gamma m)x/(1 + gamma(mu + m)), and F(x+) - inf F = ((1 + gamma m)/(1 + gamma m + gamma mu))^2 (F(x) - inf F).
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Theorem 4.1, tightness (end of proof)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem pgd_tight (L m μ γ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (hm : -μ ≤ m) (hmL : -L ≤ m ∧ m ≤ L)
    (hγ : 0 < γ) (hγL : γ ≤ 1 / L) (x : ℝ) :
    let f : ℝ → ℝ := fun t => -(m / 2) * t ^ 2
    let h : ℝ → EReal := fun t => (((μ + m) / 2 * t ^ 2 : ℝ) : EReal)
    LSmooth L f ∧ WeaklyConvex m f ∧ ProperExt h ∧ LowerSemicontinuous h ∧ ConvexExt h ∧
      IsGLB (Set.range fun z => (f z : EReal) + h z) ((0 : ℝ) : EReal) ∧
      (∀ z, ∀ g ∈ subdiff h z,
        (f z : EReal) + h z - ((0 : ℝ) : EReal) ≤ ((‖∇ f z + g‖ ^ 2 / (2 * μ) : ℝ) : EReal)) ∧
      IsProx h γ (x - γ • ∇ f x) ((1 + γ * m) * x / (1 + γ * (μ + m))) ∧
      (f ((1 + γ * m) * x / (1 + γ * (μ + m))) : EReal) + h ((1 + γ * m) * x / (1 + γ * (μ + m)))
          - ((0 : ℝ) : EReal)
        = ((((1 + γ * m) / (1 + γ * m + γ * μ)) ^ 2 : ℝ) : EReal) * ((f x : EReal) + h x - ((0 : ℝ) : EReal)) := by
  sorry

end CortildKetels2026
