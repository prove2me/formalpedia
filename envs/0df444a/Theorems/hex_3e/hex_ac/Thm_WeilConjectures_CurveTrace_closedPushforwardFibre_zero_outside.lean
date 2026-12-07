-- Prove2me | Theorems.hex_3e.hex_ac.Thm_WeilConjectures_CurveTrace_closedPushforwardFibre_zero_outside
-- name    : WeilConjectures.CurveTrace.closedPushforwardFibre_zero_outside
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:56:21.061864+00:00
-- url     : https://prove2.me/theorems/3eacc290-d3e6-57b6-9b2a-016115647802
-- title:
--   The stalk of a closed pushforward vanishes at geometric points outside the closed subscheme
-- statement:
--   Let $i:Z\to X$ be a closed immersion, $F$ an abelian étale sheaf on $Z$ and $s$ a geometric point of $X$ (separably closed $\Omega$) not in the image of $i$. Then the stalk of $i_*F$ at $s$ is zero.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ X)
variable [IsSepClosed Ω] (F : SmallEtaleAbelianSheaf Z)

theorem WeilConjectures.CurveTrace.closedPushforwardFibre_zero_outside (hs : s default ∉ Set.range i) :
    IsZero ((sf (Scheme.pointSmallEtale s)).obj ((smallEtalePushforward i).obj F)) := by sorry
