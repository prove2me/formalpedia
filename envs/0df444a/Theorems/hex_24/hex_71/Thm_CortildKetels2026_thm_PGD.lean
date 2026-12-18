-- Prove2me | Theorems.hex_24.hex_71.Thm_CortildKetels2026_thm_PGD
-- name    : CortildKetels2026.thm_PGD
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:15:53.333576+00:00
-- url     : https://prove2.me/theorems/24713dff-5df6-5794-a86d-1f0b4c71d13e
-- title:
--   Theorem 4.1: PGD under subgradient PL satisfies F(x_K) - inf F <= prod ((1 + gamma_k m)/(1 + gamma_k m + gamma_k mu))^2 (F(x_0) - inf F)
-- statement:
--   Under the hypotheses of Theorem 4.1 (f L-smooth and m-weakly convex, h proper lsc convex, F = f + h with subgradient PL parameter mu > 0), proximal-gradient descent with steps gamma_k in (0, 1/L] from x_0 in dom h satisfies F(x_K) - inf F <= (product over k < K of ((1 + gamma_k m)/(1 + gamma_k m + gamma_k mu))^2)(F(x_0) - inf F).
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Theorem 4.1 (thm:PGD)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem thm_PGD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (h : E → EReal) (L m μ : ℝ) (hL : 0 < L) (hf : LSmooth L f)
    (hm : -L ≤ m ∧ m ≤ L) (hwc : WeaklyConvex m f)
    (hprop : ProperExt h) (hlsc : LowerSemicontinuous h) (hconv : ConvexExt h) (hμ : 0 < μ)
    (Finf : ℝ) (hFinf : IsGLB (Set.range fun z => (f z : EReal) + h z) (Finf : EReal))
    (hPL : ∀ z, h z ≠ ⊤ → ∀ g ∈ subdiff h z,
      (f z : EReal) + h z - Finf ≤ ((‖∇ f z + g‖ ^ 2 / (2 * μ) : ℝ) : EReal))
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k ∧ γ k ≤ 1 / L) (x : ℕ → E) (hx0 : h (x 0) ≠ ⊤)
    (hx : ∀ k, IsProx h (γ k) (x k - γ k • ∇ f (x k)) (x (k + 1))) (K : ℕ) :
    (f (x K) : EReal) + h (x K) - Finf
      ≤ ((∏ k ∈ Finset.range K, ((1 + γ k * m) / (1 + γ k * m + γ k * μ)) ^ 2 : ℝ) : EReal)
        * ((f (x 0) : EReal) + h (x 0) - Finf) := by
  sorry

end CortildKetels2026
