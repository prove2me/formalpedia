-- Prove2me | Theorems.hex_21.hex_23.Thm_WeilConjectures_PoincareDuality_TraceFK_bijective_res_phiY_const_two
-- name    : WeilConjectures.PoincareDuality.TraceFK.bijective_res_phiY_const_two
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:17.931145+00:00
-- url     : https://prove2.me/theorems/2123c0ac-ef9b-54f5-8fbb-36ec3bc9379f
-- title:
--   Restriction to the closed fibre for constant coefficients in degree two
-- statement:
--   For $Y$ a base change of $\mathbb P^1_{\mathbb Z}$ and a geometric point with noetherian strict henselizations, restriction from the base change of $Y$ to the strict henselization to its closed fibre is bijective on $H^2$ of $\mathbb Z/m$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points

open WeilConjectures WeilConjectures.TraceFormula WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.Etale.GabberAffine WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.P1Proper
open WeilConjectures.P1Proper.Torsor0A5G
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.PoincareDuality.TraceFK.bijective_res_phiY_const_two {W Y W' Y' : Scheme.{0}}
    {f : Y ⟶ W} {q : Y ⟶ P1 (ULift.{0} ℤ)} {c : W ⟶ SZ}
    (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c) [QuasiCompact f] [QuasiSeparated f]
    {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W}
    {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ W')
    [IsNoetherianRing (OSh (s' ≫ g))] [IsNoetherianRing (OSh s')]
    (hE : ESurj0A48 (OSh (s' ≫ g))) (hE' : ESurj0A48 (OSh s'))
    (m : ℕ) [NeZero m] (hm : (m : kG (s' ≫ g)) ≠ 0) :
    Function.Bijective (WeilConjectures.Etale.GabberAffine.res (phiY h s')
      ((smallEtalePullback (psh (s' ≫ g) f)).obj (constZN Y m)) 2) := by sorry
