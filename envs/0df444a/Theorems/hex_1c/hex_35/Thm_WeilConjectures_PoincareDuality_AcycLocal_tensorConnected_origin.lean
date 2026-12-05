-- Prove2me | Theorems.hex_1c.hex_35.Thm_WeilConjectures_PoincareDuality_AcycLocal_tensorConnected_origin
-- name    : WeilConjectures.PoincareDuality.AcycLocal.tensorConnected_origin
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:41.467809+00:00
-- url     : https://prove2.me/theorems/1c35f3a5-c853-5ad9-8b6b-987eb1280081
-- title:
--   Connectedness of the fibre at the origin of the affine line
-- statement:
--   Let $A$ be a noetherian henselian local ring and $\varphi:A\to K$ with $K$ algebraic over $A$. Then $\mathrm{THens}(A,\mathfrak m_A)\otimes_AK$ has no nontrivial idempotent.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), Lemme 2.5 and its proof, p. 128 (PDF p. 135): the geometric fibres of Spec A{t} over Spec A are connected, of cohomological dimension ≤ 1 and 1-aspherical. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open WeilConjectures.Etale.Henselization WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.AcycLocal.tensorConnected_origin (A : Type) [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
    {K : Type} [Field K] (φ : A →+* K) (hφ : IsAlgOver φ) :
    TensorConnected (tBase A (maximalIdeal A)) φ := by sorry
