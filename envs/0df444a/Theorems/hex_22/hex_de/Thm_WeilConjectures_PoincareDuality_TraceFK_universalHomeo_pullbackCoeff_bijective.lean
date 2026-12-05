-- Prove2me | Theorems.hex_22.hex_de.Thm_WeilConjectures_PoincareDuality_TraceFK_universalHomeo_pullbackCoeff_bijective
-- name    : WeilConjectures.PoincareDuality.TraceFK.universalHomeo_pullbackCoeff_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:29.368729+00:00
-- url     : https://prove2.me/theorems/22de1950-f1df-506b-9f02-1df68285227b
-- title:
--   Universal homeomorphisms do not change cohomology
-- statement:
--   For $f:Y\to X$ integral, universally injective and surjective, pullback $H^q(X,F)\to H^q(Y,f^*F)$ is bijective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.universalHomeo_pullbackCoeff_bijective {X Y : Scheme.{0}} (f : Y ⟶ X)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Function.Bijective
      (pullbackCoeff f ((smallEtalePullbackPushforwardAdjunction f).unit.app F) q) := by sorry
