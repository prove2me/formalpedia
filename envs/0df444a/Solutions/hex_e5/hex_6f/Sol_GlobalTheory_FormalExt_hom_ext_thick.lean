-- Prove2me | solution 1 for GlobalTheory.FormalExt.hom_ext_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:38:36.190944+00:00
-- url     : https://prove2.me/submissions/5940368a-deca-482b-b30f-b268ba5fea9f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_24.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralAndIsNormalSchemeOfSmoothDvr
import Definitions.hex_cf.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenImmersionSpMapOfIsDiscreteValuationRing
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_2f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoExtendsSemiAbelianDvrInducingFormal
import Theorems.hex_de.hex_50.Thm_GlobalTheory_FormalExt_map_eq_iff
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_02.hex_bd.Thm_GlobalTheory_sec_eq_zero_and_hom_eq_of_thickenings
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.FormalExt
variable {R : Type} [CommRing R] (I : Ideal R)
namespace GlobalTheory.FormalExt
theorem _root_.solution [IsNoetherianRing R] (hI : I ≤ Ideal.jacobson ⊥) (H : Over (Spec (CommRingCat.of R)))
    [GrpObj H] [Smooth H.hom] [GeometricallyConnected H.hom] {X : Over (Spec (CommRingCat.of R))}
    [IsSeparated X.hom] {a b : H ⟶ X}
    (h : ∀ e, (Over.pullback (thick R I e)).map a = (Over.pullback (thick R I e)).map b) : a = b :=
  (GlobalTheory.sec_eq_zero_and_hom_eq_of_thickenings R I hI H).2 X a b fun e =>
    ((map_eq_iff I e a _).1 (h e)).trans ((map_eq_iff I e b _).1 rfl).symm
end GlobalTheory.FormalExt
