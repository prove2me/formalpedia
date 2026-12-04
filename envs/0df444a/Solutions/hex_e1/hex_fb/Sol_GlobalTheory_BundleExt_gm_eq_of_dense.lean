-- Prove2me | solution 1 for GlobalTheory.BundleExt.gm_eq_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:37:53.66898+00:00
-- url     : https://prove2.me/submissions/b62b7dbc-f535-4e44-b068-9cf77b13065b

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
import Theorems.hex_e0.hex_c9.Thm_GlobalTheory_BundleExt_fn_ext_dense
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BundleExt
open TopologicalSpace
variable {X₀ X Y : Scheme.{0}}
namespace GlobalTheory.BundleExt
theorem _root_.solution (q₀ : X₀ ⟶ X) [QuasiCompact q₀] [IsSchemeTheoreticallyDominant q₀] (g : Y ⟶ X) [Flat g]
    {W : X.Opens} (s : Γ(X, W)ˣ) (v : Γ(Y, ⊤)ˣ)
    (h : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ Y) (r : Z ⟶ X₀) (z : Z), r ≫ q₀ = ρ ≫ g → g (ρ z) ∈ W →
      gm (ρ ≫ g) z W s = gm ρ z ⊤ v) {Z : Scheme.{0}} (ρ : Z ⟶ Y) (z : Z) (hz : g (ρ z) ∈ W) :
    gm (ρ ≫ g) z W s = gm ρ z ⊤ v := by
  have e : pullU g W s = res le_top v := Units.ext (fn_ext_dense q₀ g fun Z ρ r z hr hz => by
    rw [gs_unit ρ z _ hz, gs_unit ρ z _ hz, gm_pull ρ g z W hz, gm_res ρ z _ hz, h Z ρ r z hr hz])
  rw [← gm_pull ρ g z W hz, e, gm_res ρ z _ hz]
end GlobalTheory.BundleExt
