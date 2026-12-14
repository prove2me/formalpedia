-- Prove2me | Theorems.hex_3c.hex_e1.Thm_SimpleOmega94_poly_intercept_bounds
-- name    : SimpleOmega94.poly_intercept_bounds
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:44:49.288309+00:00
-- url     : https://prove2.me/theorems/3ce1a6bf-99ee-5c38-a187-64228c94daf0
-- title:
--   Intercept bounds and the tangent line for the reparametrized profile ($\omega = 9/4$, Step 1c)
-- statement:
--   Let $\beta_\varphi=\left(\sup_{t>0}(F_\varphi(t)-\sigma_\varphi t)\right)/\sigma_\varphi$ be the normalized intercept. Then:
--
--   1. $\beta_\varphi\ge 0$;
--   2. $\beta_\varphi+\beta_{\varphi^{(12)}}\le 1$;
--   3. $F_\varphi(t)\le\sigma_\varphi\,(t+\beta_\varphi)$ for all $t>0$.
-- source:
--   Sub-conjunction of SimpleOmega94.poly_profile_concavity_and_tripling (https://prove2.me/theorems/abb6c736-87e9-5fca-8fe1-a19e669ad5a5); self-contained proof of ω = 9/4, Section 2, Theorem 2.2 Step 1 (Concavity and slopes).

import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem poly_intercept_bounds {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (hθ₃ : 0 < (MME.mmTensorData K).θ₃ φ) :
    0 ≤ polyIntercept φ ∧
    polyIntercept φ + polyIntercept (permPoint φ (Equiv.swap 1 2)) ≤ 1 ∧
    (∀ t : ℝ, 0 < t → polyF φ t ≤ polySlope φ * (t + polyIntercept φ)) := by sorry

end SimpleOmega94
