-- Prove2me | Theorems.hex_48.hex_63.Thm_WeilConjectures_Etale_adjoinRoot_map_mk
-- name    : WeilConjectures.Etale.adjoinRoot_map_mk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:27.320498+00:00
-- url     : https://prove2.me/theorems/4863eccd-b032-5ab9-b72b-ed9b63b96506
-- title:
--   Functoriality of adjoining a root on classes
-- statement:
--   For a ring map $f:R\to S$ and $p,r\in R[X]$, the induced map $R[X]/(p)\to S[X]/(f(p))$ sends the class of $r$ to the class of $f(r)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial

theorem WeilConjectures.Etale.adjoinRoot_map_mk {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X])
    (r : R[X]) :
    AdjoinRoot.map f p (p.map f) dvd_rfl (AdjoinRoot.mk p r) = AdjoinRoot.mk (p.map f) (r.map f) := by sorry
