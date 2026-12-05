-- Prove2me | Theorems.hex_06.hex_ee.Thm_WeilConjectures_ArtinApprox_Lemma512_coeff_remPoly
-- name    : WeilConjectures.ArtinApprox.Lemma512.coeff_remPoly
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:30.86205+00:00
-- url     : https://prove2.me/theorems/06eead5d-8b94-5ea2-a49d-fe5e01dfa331
-- title:
--   Coefficients of `remPoly`
-- statement:
--   The $k$-th coefficient of `remPoly a` $=\sum_{l<d}a_lX^l$ is $a_k$ for $k<d$ and $0$ otherwise.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic

open WeilConjectures WeilConjectures.ArtinApprox
open WeilConjectures.ArtinApprox.Lemma512
open IsLocalRing
universe u
open Polynomial
variable {T : Type*} [CommRing T] {d : ℕ}

theorem WeilConjectures.ArtinApprox.Lemma512.coeff_remPoly (a : Fin d → T) (k : ℕ) :
    (remPoly a).coeff k = if h : k < d then a ⟨k, h⟩ else 0 := by sorry
