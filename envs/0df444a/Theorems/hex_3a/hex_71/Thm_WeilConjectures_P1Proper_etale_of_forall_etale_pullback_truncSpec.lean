-- Prove2me | Theorems.hex_3a.hex_71.Thm_WeilConjectures_P1Proper_etale_of_forall_etale_pullback_truncSpec
-- name    : WeilConjectures.P1Proper.etale_of_forall_etale_pullback_truncSpec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:35:04.941702+00:00
-- url     : https://prove2.me/theorems/3a71ea21-ae41-5a8a-b9ae-79e5215e6014
-- title:
--   Étaleness of a finite morphism from étaleness on all thickenings
-- statement:
--   Let $R$ be noetherian, $I$ contained in the Jacobson radical, $f:X\to\operatorname{Spec}R$ and $G:U\to X$ finite. If the base change of $G$ to every $X\times_R R/I^{n+1}$ is étale, then $G$ is étale.
-- source:
--   Stacks Project, Tag 0A48 (context); local flatness criterion; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_b3.Def_WeilConjectures_P1Proper_AdicTruncations

open WeilConjectures
open WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R}
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

theorem WeilConjectures.P1Proper.etale_of_forall_etale_pullback_truncSpec (hI : I ≤ Ideal.jacobson ⊥)
    (hG : ∀ n : ℕ, Etale (pullback.snd G (pullback.fst f (truncSpec R I n)))) :
    Etale G := by sorry
