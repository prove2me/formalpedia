-- Prove2me | Theorems.hex_04.hex_ec.Thm_WeilConjectures_Etale_exists_connected_path_generalLinearGroup
-- name    : WeilConjectures.Etale.exists_connected_path_generalLinearGroup
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:04.036319+00:00
-- url     : https://prove2.me/theorems/04ece04e-da4f-5a53-89cf-ef6c26cf5703
-- title:
--   Any invertible matrix is joined to the identity over a connected base
-- statement:
--   For a field $K$ and $g\in GL_d(K)$, there are a finitely generated $K$-algebra $B$ with $\mathrm{Spec}B$ connected, $M\in GL_d(B)$ and two $K$-points $\varphi_0,\varphi_1:B\to K$ with $\varphi_0(M)=1$ and $\varphi_1(M)=g$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.8 and 2.8.2, p. 357 (a connected algebraic group acting on $E^d_S$ acts trivially on these sheaves); Elementary commutative algebra; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.exists_connected_path_generalLinearGroup (K : Type) [Field K] (d : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin d) K) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B), Algebra.FiniteType K B ∧
      ConnectedSpace (Spec (.of B)) ∧ ∃ (M : Matrix.GeneralLinearGroup (Fin d) B) (φ₀ φ₁ : B →ₐ[K] K),
        Matrix.GeneralLinearGroup.map φ₀.toRingHom M = 1 ∧
          Matrix.GeneralLinearGroup.map φ₁.toRingHom M = g := by sorry
