-- Prove2me | Theorems.hex_47.hex_5b.Thm_GlobalTheory_GenericTriv_exists_gen_of_fibre
-- name    : GlobalTheory.GenericTriv.exists_gen_of_fibre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:59:25.243608+00:00
-- url     : https://prove2.me/theorems/475bd83a-73fe-5da0-90f4-6d60f204aa9d
-- title:
--   Generic Triv: exists gen of fibre
-- statement:
--   The Generic Triv construction uses the exists gen of fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsGenOfGenericFibre.lean#L179-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsGenOfGenericFibre.lean#L179-L250

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.GenericTriv
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.GenericTriv.exists_gen_of_fibre {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k] (j : R →+* k)
    (hj : Function.Injective j) [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Sp R) [Smooth f]
    [GeometricallyIntegral f] (e : Sp R ⟶ X) (he : e ≫ f = 𝟙 _) (π : Y ⟶ X) (f' : Y ⟶ Sp k)
    (H : IsPullback π f' f (spMap j)) (hs : Function.Surjective f'.appTop.hom) {N : LB X} (hN : N.IsLB)
    (ρ : (N.pull e).Gen) (hρ : ρ.IsGen) (t : (N.pull π).Gen) (ht : t.IsGen) : ∃ u : N.Gen, u.IsGen := by sorry
