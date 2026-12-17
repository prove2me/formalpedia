-- Prove2me | Theorems.hex_02.hex_9e.Thm_GlobalTheory_LBLift_exists_fac_quot
-- name    : GlobalTheory.LBLift.exists_fac_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:43:55.698499+00:00
-- url     : https://prove2.me/theorems/029ed307-775b-5746-8409-f877d3b8072b
-- title:
--   LBLift: exists fac quot
-- statement:
--   The LBLift construction uses the exists fac quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasProperSmoothDualRepresentativeOfSqZero.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasProperSmoothDualRepresentativeOfSqZero.lean#L60-L70

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_34.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdditiveLineBundleFamilyOfGeometricFibresStatement
import Definitions.hex_92.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentingSchemeOfFiniteSurjectiveLiftStatement
import Definitions.hex_7b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianStructureCohomologyStatementStatement
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveClassDegreeTwoStructureSheafVanishStatement
import Definitions.hex_a5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveDegreeTwoExtensionStatement
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveClassDegreeTwoVanishAffineBasesStatement
import Definitions.hex_5c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoefficientExtensionH2ClassStatement
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleCorrectionSquareZeroIdealStatement
import Definitions.hex_eb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallAffineBasisAndTransitionUnitsLiftStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftOfStrictCocycleStatement
import Definitions.hex_1e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeRelationOfPullbackIsoThickeningStatement
import Definitions.hex_5f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartSmoothLiftSqZeroStatement
import Definitions.hex_b3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyReductionLiftsLineBundleStatement
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeOfSqZero
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LBLift

theorem GlobalTheory.LBLift.exists_fac_quot {R K : Type} [CommRing R] [Field K] (J : Ideal R) (hJ : J ^ 2 = ⊥) (s : Sp K ⟶ Sp R) :
    ∃ s' : Sp K ⟶ Sp (R ⧸ J), s' ≫ spMap (Ideal.Quotient.mk J) = s := by sorry
