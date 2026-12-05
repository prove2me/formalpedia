-- Prove2me | Theorems.hex_38.hex_b2.Thm_WeilConjectures_Etale_linearSubstIso_isPullback
-- name    : WeilConjectures.Etale.linearSubstIso_isPullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:50.221159+00:00
-- url     : https://prove2.me/theorems/38b25914-2911-5fdd-8838-9af0e8e85daa
-- title:
--   Linear substitutions are compatible with base change
-- statement:
--   For a ring map $\varphi:R\to R'$, $d$ and $M\in GL_d(R)$, the square formed by $e_M$, $e_{\varphi(M)}$ and the maps $\mathbb A^d_{R'}\to\mathbb A^d_R$ induced by $\varphi$ is cartesian.
-- source:
--   Elementary commutative algebra; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_cc.Def_WeilConjectures_Etale_LinearSubst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.linearSubstIso_isPullback {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (d : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin d) R) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ)))
      (linearSubstIso R' d (Matrix.GeneralLinearGroup.map φ M)).hom (linearSubstIso R d M).hom
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ))) := by sorry
