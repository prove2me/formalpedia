-- Prove2me | Theorems.hex_11.hex_8d.Thm_P2M_GlobalTheory_CMModel_j_mul___eq_394f706e4baf
-- name    : P2M_GlobalTheory_CMModel_j_mul___eq_394f706e4baf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:53:40.893816+00:00
-- url     : https://prove2.me/theorems/118d6e94-db52-5188-8df5-aa43022e9047
-- title:
--   P2 M Global Theory CMModel j mul   eq 394f706e4baf: P2 M Global Theory CMModel j mul   eq 394f706e4baf
-- statement:
--   The P2 M Global Theory CMModel j mul   eq 394f706e4baf construction uses the P2 M Global Theory CMModel j mul   eq 394f706e4baf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticCurveLatticePeriodForm.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticCurveLatticePeriodForm.lean#L20-L23

import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_85.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEllipticCurvePolarisedLatticeFamily
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_ad.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCurveLatticePeriodForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.CMModel

theorem P2M_GlobalTheory_CMModel_j_mul___eq_394f706e4baf (F : Type) [Field F] (W : WeierstrassCurve F) [W.IsElliptic] :
    W.j * W.Δ = W.c₄ ^ 3 := by sorry

alias «GlobalTheory».«CMModel».«j_mul_Δ_eq» := P2M_GlobalTheory_CMModel_j_mul___eq_394f706e4baf
