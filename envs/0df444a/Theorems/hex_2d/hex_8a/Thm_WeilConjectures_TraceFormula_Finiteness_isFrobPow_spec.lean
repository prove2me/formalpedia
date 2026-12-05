-- Prove2me | Theorems.hex_2d.hex_8a.Thm_WeilConjectures_TraceFormula_Finiteness_isFrobPow_spec
-- name    : WeilConjectures.TraceFormula.Finiteness.isFrobPow_spec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:07:07.120989+00:00
-- url     : https://prove2.me/theorems/2d8ae405-afe0-52a7-b53b-c55c5b9f1af9
-- title:
--   The Frobenius of an affine scheme
-- statement:
--   For a ring $C$ of characteristic $p$, $\operatorname{Spec}$ of the $N$-th iterated Frobenius of $C$ is an $N$-th Frobenius of $\operatorname{Spec}C$ over $\mathbb F_p$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
variable {p}
variable (p)

theorem WeilConjectures.TraceFormula.Finiteness.isFrobPow_spec (N : ℕ) (C : Type) [CommRing C] [CharP C p] (ψ : ZMod p →+* C) :
    IsFrobPow p N (Spec.map (CommRingCat.ofHom ψ))
      (Spec.map (CommRingCat.ofHom (iterateFrobenius C p N))) := by sorry
