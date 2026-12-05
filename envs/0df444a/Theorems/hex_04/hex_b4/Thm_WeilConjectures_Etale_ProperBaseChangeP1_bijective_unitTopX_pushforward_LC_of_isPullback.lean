-- Prove2me | Theorems.hex_04.hex_b4.Thm_WeilConjectures_Etale_ProperBaseChangeP1_bijective_unitTopX_pushforward_LC_of_isPullback
-- name    : WeilConjectures.Etale.ProperBaseChangeP1.bijective_unitTopX_pushforward_LC_of_isPullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:25.064992+00:00
-- url     : https://prove2.me/theorems/04b44ffc-9833-5abd-b9a1-b7867ec21a45
-- title:
--   Global sections of a finite pushforward of locally constant functions along a subscheme
-- statement:
--   Let $i:Z\to X$ (universe $u$), $\pi:Y\to X$ finite, $M$ an abelian group and $Z'=Y\times_XZ$ with projection $g':Z'\to Y$. If pullback of locally constant $M$-valued functions along $g'$ is bijective, then the unit map $F(X)\to(i^{*}F)(Z)$ on global sections is bijective for $\pi_*\mathcal{LC}_M$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c8.hex_ab.Def_WeilConjectures_Etale_ProperBaseChangeP1Generic

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProperBaseChangeP1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.HenselPair
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem WeilConjectures.Etale.ProperBaseChangeP1.bijective_unitTopX_pushforward_LC_of_isPullback (M : Ab.{u + 1}) {Y Z' : Scheme.{u}}
    (π : Y ⟶ X) [IsFinite π] {g' : Z' ⟶ Y} {f' : Z' ⟶ Z} (h : IsPullback g' f' π i)
    (hg' : Function.Bijective (lcComap M g')) :
    Function.Bijective (unitTopX i ((smallEtalePushforward π).obj (LocConstU.LC M))) := by sorry
