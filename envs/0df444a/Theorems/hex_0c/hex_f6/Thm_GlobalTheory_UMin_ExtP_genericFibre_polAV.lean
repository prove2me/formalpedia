-- Prove2me | Theorems.hex_0c.hex_f6.Thm_GlobalTheory_UMin_ExtP_genericFibre_polAV
-- name    : GlobalTheory.UMin.ExtP.genericFibre_polAV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:56:08.551866+00:00
-- url     : https://prove2.me/theorems/0cf6b3ac-7ef5-5f15-95dc-e6b444746965
-- title:
--   Ext P: generic Fibre pol AV
-- statement:
--   The Ext P construction uses the generic Fibre pol AV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedPointExtendsAlongThetaMap.lean#L29-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedPointExtendsAlongThetaMap.lean#L29-L47

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_49.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveHomogeneousCoordsBasicPropertiesStatement
import Definitions.hex_69.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectiveSpacePointOfUnitCoordinateStatement
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapCoordsOfSymmetricThetaIsomorphicFibreStatement
import Definitions.hex_59.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveHomogeneousCoordsFieldDetermineDescendStatement
import Definitions.hex_c9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSymmetricFunctionValuesInGroundFieldStatement
import Definitions.hex_52.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisationSectionNonvanishingClosedFibreStatement
import Definitions.hex_bb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSymmetricFunctionsIntegralUnitNormalLocalDoStatement
import Definitions.hex_a2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreIffOfGrpPullbackStatement
import Definitions.hex_fa.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTripleFibrePrincipallyPolarisedDimensio
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratesSectionsOfThetaSymmetricFunctionsNeZeroStatement
import Definitions.hex_4a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamilyFibreEqUniformisedPullbackGenericFibre
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_11.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointExtendsAlongThetaMap
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.ExtP

theorem GlobalTheory.UMin.ExtP.genericFibre_polAV : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (R : Type) [CommRing R] [IsDomain R] (y : Sp (FractionRing R) ⟶ Xo.XF c) (t : SAB H (Sp R)), GenOf Xo c y t → ∃ (P : PolAV (Sp (FractionRing R))) (α : P.A.left ⟶ Xo.univ.t.G.left) (α' : P.A.left ⟶ t.G.left), P.g = Module.finrank ℚ E / 2 * (Dw.p + Dw.q) ∧ IsGrpPullback P.A Xo.univ.t.G (y ≫ pullback.fst _ _) α ∧ LBIso P.L (Xo.univ.t.PP.L.pull α) ∧ IsGrpPullback P.A t.G (jK R) α' ∧ LBIso P.L (t.PP.L.pull α') := by sorry
