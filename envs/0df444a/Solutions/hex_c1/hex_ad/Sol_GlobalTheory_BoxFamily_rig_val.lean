-- Prove2me | solution 1 for GlobalTheory.BoxFamily.rig_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:45:04.215314+00:00
-- url     : https://prove2.me/submissions/ebc1318d-150c-4a58-9988-fc6d4cf9d320

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Theorems.hex_74.hex_e8.Thm_GlobalTheory_BoxFamily_mapsAt_val
import Theorems.hex_57.hex_26.Thm_GlobalTheory_BoxFamily_val_finProd
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {Z : Scheme.{0}} {y : Z} {J : (Z ⟶ D.P.A.left) → D.P.L.ι} {J' : (Z ⟶ D'.P.A.left) → D'.P.L.ι}
  (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J')
include hJ hJ'
namespace GlobalTheory.BoxFamily
theorem _root_.solution (r : Z ⟶ (TK R).left) :
    om pD.w y J J' (r ≫ (toUnit (TK R)).left ≫ eSec D'.P.A) * val D'.rigK r y J' = ∏ _i : Fin j, val D.rigK r y J := by
  obtain ⟨b, h₁, h₂⟩ := pD.w_rig
  have e₁ := mapsAt_val pD.w (eSec D'.P.A) 1 D'.rig b h₁ (r ≫ (toUnit (TK R)).left) y hJ hJ'
  rw [zpow_one, Category.assoc] at e₁
  have e₂ := (val_corr hJ h₂ (r ≫ (toUnit (TK R)).left)).trans (val_finProd _ _ _ _ y hJ)
  refine (congrArg₂ (· * ·) rfl (val_pull hJ' _ _ _)).trans (e₁.symm.trans (e₂.trans ?_))
  exact Finset.prod_congr rfl fun _ _ => (val_pull hJ _ _ _).symm
end GlobalTheory.BoxFamily
