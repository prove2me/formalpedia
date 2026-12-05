-- Prove2me | Theorems.hex_0a.hex_10.Thm_WeilConjectures_Etale_linearSubstIso_perm_hom
-- name    : WeilConjectures.Etale.linearSubstIso_perm_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:49.906809+00:00
-- url     : https://prove2.me/theorems/0a100a31-bd13-558f-aa99-ff96ec877fdf
-- title:
--   The linear substitution given by a permutation matrix is the renaming of variables
-- statement:
--   For a field $K$, a $K$-algebra $A$, $d\in\mathbb N$ and a permutation $\sigma$ of $\{0,\dots,d-1\}$, the automorphism of $\mathbb A^d_A$ given by the linear substitution with the permutation matrix of $\sigma^{-1}$ (mapped to $GL_d(A)$; `linearSubstIso`) equals $\operatorname{Spec}$ of the renaming of variables by $\sigma$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization (renaming of polynomial variables). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_cc.Def_WeilConjectures_Etale_LinearSubst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.linearSubstIso_perm_hom {K : Type} [Field K] (A : Type) [CommRing A] [Algebra K A] (d : ℕ)
    (σ : Equiv.Perm (Fin d)) :
    (linearSubstIso A d (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin d) (R := K)).toHomUnits σ⁻¹))).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) σ).toRingHom) := by sorry
