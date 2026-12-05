-- Prove2me | Theorems.hex_41.hex_13.Thm_WeilConjectures_TraceFormula_Finiteness_injective_of_map_one_ne_zero
-- name    : WeilConjectures.TraceFormula.Finiteness.injective_of_map_one_ne_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:37.539625+00:00
-- url     : https://prove2.me/theorems/411390d1-f1eb-58ab-9d2b-158bb51a5c30
-- title:
--   A map from Z/ℓ not killing 1 is injective
-- statement:
--   For a prime $\ell$ and a group map $f:\mathbb Z/\ell\to A$ with $f(1)\ne0$, $f$ is injective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.injective_of_map_one_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] {A : Ab.{1}} (f : ZN.{0} ℓ ⟶ A)
    (hf : f (ULift.up 1) ≠ 0) : Function.Injective f := by sorry
