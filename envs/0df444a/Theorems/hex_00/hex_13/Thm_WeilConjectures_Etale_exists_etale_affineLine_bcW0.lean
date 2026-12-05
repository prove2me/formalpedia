-- Prove2me | Theorems.hex_00.hex_13.Thm_WeilConjectures_Etale_exists_etale_affineLine_bcW0
-- name    : WeilConjectures.Etale.exists_etale_affineLine_bcW0
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:16.565952+00:00
-- url     : https://prove2.me/theorems/0013277d-611b-55d8-8e21-f3ff4fafac74
-- title:
--   An étale map to the affine line after base change
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. Assume $W\xrightarrow{e}X\xrightarrow{f}\operatorname{Spec}B$ equals $W\xrightarrow{u}\mathbb A^1_B\to\operatorname{Spec}B$ with $u$ étale, and $j_0$ étale. Then for every ring map $\varphi:B\to O$ there is an étale $c:W_{0,O}\to\mathbb A^1_O$ whose composite with $\mathbb A^1_O\to\operatorname{Spec}O$ is the structure map of $W_{0,O}$.
-- source:
--   Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Section 18 (Base change in algebraic geometry), p. 33. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

theorem WeilConjectures.Etale.exists_etale_affineLine_bcW0 {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] (u : W ⟶ Spec (.of B[X]))
    [AlgebraicGeometry.Etale u] (hu : e ≫ D.f = u ≫ piA1 B) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] {O : Type} [CommRing O] (φ : B →+* O) :
    ∃ c : bcW₀ D e j₀ φ ⟶ Spec (.of O[X]), AlgebraicGeometry.Etale c ∧ c ≫ piA1 O = bcPi D e j₀ φ := by sorry
