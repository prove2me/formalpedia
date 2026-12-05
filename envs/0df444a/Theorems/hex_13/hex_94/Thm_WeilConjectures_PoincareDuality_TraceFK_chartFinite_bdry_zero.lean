-- Prove2me | Theorems.hex_13.hex_94.Thm_WeilConjectures_PoincareDuality_TraceFK_chartFinite_bdry_zero
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartFinite_bdry_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:07:37.203264+00:00
-- url     : https://prove2.me/theorems/13947de9-180e-590c-92ea-68dd2f8a7673
-- title:
--   Finite pushforward commutes with the first boundary map
-- statement:
--   For finite $f$, short exact sequences $S$ on $X$ and $T$ on $Y$ and a map $f_*S\to T$, the boundary $H^0\to H^1$ commutes with the induced maps.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartFinite_bdry_zero {S : ShortComplex (SmallEtaleAbelianSheaf X)}
    {T : ShortComplex (SmallEtaleAbelianSheaf Y)} (hs : S.ShortExact) (ht : T.ShortExact)
    (a : S.map (smallEtalePushforward f) ⟶ T) (z : S.X₃.H 0) :
    Sheaf.H.map a.τ₁ 1 ((HFiniteEquiv f S.X₁ 1).symm (bdry hs 0 z)) =
      bdry ht 0 (Sheaf.H.map a.τ₃ 0 ((HFiniteEquiv f S.X₃ 0).symm z)) := by sorry
