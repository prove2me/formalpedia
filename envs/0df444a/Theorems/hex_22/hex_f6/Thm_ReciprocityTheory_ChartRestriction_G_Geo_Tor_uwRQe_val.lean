-- Prove2me | Theorems.hex_22.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_val
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.uwRQe_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:53:37.299286+00:00
-- url     : https://prove2.me/theorems/22f604f4-f498-4d8e-a93f-67889e6b6e8c
-- title:
--   Tor: uw RQe val
-- statement:
--   The Tor construction uses the uw RQe val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/UwRQeIsNsmul.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/UwRQeIsNsmul.lean#L123-L126

import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) {F F' : Type} [Field F]
  [Algebra (FractionRing R) F] [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : ∀ r : FractionRing R, f (algebraMap _ F r) = algebraMap _ F' r)
include hf

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.uwRQe_val (g : Out.GtPtF D F) (χ : D.X) {Z : Scheme.{0}} (r : Z ⟶ (Out.TF (R := R) F').left) (z : Z)
    (J : (Z ⟶ D.P.A.left) → D.P.L.ι) (hJ : Good D.P.L z J) :
    val ((uwRQe_ext D f hf g).s χ) r z J = val (g.s χ) (r ≫ spMap f) z J := by sorry
