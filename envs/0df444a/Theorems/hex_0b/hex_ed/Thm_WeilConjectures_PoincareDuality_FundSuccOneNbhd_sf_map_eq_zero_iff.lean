-- Prove2me | Theorems.hex_0b.hex_ed.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_sf_map_eq_zero_iff
-- name    : WeilConjectures.PoincareDuality.FundSuccOneNbhd.sf_map_eq_zero_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:51.56816+00:00
-- url     : https://prove2.me/theorems/0bed0555-731a-59ce-b62a-59870b1a6ae1
-- title:
--   A map vanishes on a stalk iff its image does
-- statement:
--   For a point $\Phi$ of the étale site, $u:N\to M$ vanishes on the stalk at $\Phi$ iff the stalk of its image is zero.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale TopologicalSpace
variable {S : Scheme.{0}}

theorem WeilConjectures.PoincareDuality.FundSuccOneNbhd.sf_map_eq_zero_iff {T : Scheme.{0}} (Φ : (smallEtaleSiteTopology T).Point.{0})
    {N M : SmallEtaleAbelianSheaf T} (u : N ⟶ M) :
    (sf Φ).map u = 0 ↔ IsZero ((sf Φ).obj (Limits.image u)) := by sorry
