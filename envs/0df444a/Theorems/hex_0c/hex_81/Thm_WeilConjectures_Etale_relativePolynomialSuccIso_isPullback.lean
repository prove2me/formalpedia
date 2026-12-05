-- Prove2me | Theorems.hex_0c.hex_81.Thm_WeilConjectures_Etale_relativePolynomialSuccIso_isPullback
-- name    : WeilConjectures.Etale.relativePolynomialSuccIso_isPullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:36.021275+00:00
-- url     : https://prove2.me/theorems/0c812fc8-3aac-51f2-a6e3-285ee73da9b5
-- title:
--   The identification $A[x_1,\dots,x_{d+1}]=A[x_1,\dots,x_d][x]$ is compatible with base change
-- statement:
--   For a ring map $\varphi:A\to A'$ and $d$, the square formed by the spectra of the identifications $A[x_1,\dots,x_{d+1}]\cong A[x_1,\dots,x_d][x]$ over $A$ and $A'$ and of the maps induced by $\varphi$ is cartesian.
-- source:
--   Elementary commutative algebra; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialSuccIso)

theorem WeilConjectures.Etale.relativePolynomialSuccIso_isPullback {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (d : ℕ) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.map (σ := Fin d) φ))))
      (relativePolynomialSuccIso A' d).hom (relativePolynomialSuccIso A d).hom
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin (d + 1)) φ))) := by sorry
