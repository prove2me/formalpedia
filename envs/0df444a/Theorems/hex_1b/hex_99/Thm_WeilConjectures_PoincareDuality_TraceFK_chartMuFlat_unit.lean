-- Prove2me | Theorems.hex_1b.hex_99.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_unit
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:25:07.739739+00:00
-- url     : https://prove2.me/theorems/1b99b9d5-27f3-507c-8dc4-2001e395df8f
-- title:
--   The adjoint of the pullback of μ_n recovers it through the unit
-- statement:
--   For $f:X\to Y$, composing the unit of $f^*\dashv f_*$ at $\mu_{n,Y}$ with $f_*$ of the adjoint map $f^*\mu_n\to\mu_n$ gives the pullback map $\mu_{n,Y}\to f_*\mu_{n,X}$.
-- source:
--   Auxiliary lemma of this formalization (étale cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_unit {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) :
    (adjG f).unit.app (mu Y n) ≫ (smallEtalePushforward f).map (flat f (betaMu f n)) =
      betaMu f n := by sorry
