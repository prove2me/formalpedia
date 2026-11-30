-- Prove2me | Theorems.hex_37.hex_cd.Thm_GlobalTheory_KeyKa_KaHol_coords_iff
-- name    : GlobalTheory.KeyKa.KaHol.coords_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:35:50.193038+00:00
-- url     : https://prove2.me/theorems/37cd51b6-9330-5081-8cfa-766d37465be4
-- title:
--   Ka Hol: coords iff
-- statement:
--   The Ka Hol construction uses the coords iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulInvariantLocallyHolomorphicPeriodMatrix.lean#L79-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulInvariantLocallyHolomorphicPeriodMatrix.lean#L79-L104

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_9d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLevBasisReal
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableOnCoordOfLinearIndependent
import Definitions.hex_2b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimpleZerosMoveHolomorphically
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnifValueJacZeros
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_d9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevelStatement
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasisStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZerosStatement
import Definitions.hex_9d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSquareDeterminantComparisonIsAlgClosedStatement
import Definitions.hex_99.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrix
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KaHol
variable {g : ℕ} (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L g)

theorem GlobalTheory.KeyKa.KaHol.coords_iff {l N : ℕ} (b : Fin N → RR x l) (Th : Fin N → (Fin g → ℂ) → ℂ) (hb : ∀ k, FnPw x u (b k) (Th k))
    (f : ∀ i, Γ(x.P.A.left, x.P.L.U i)) (G : (Fin g → ℂ) → ℂ)
    (hf : ∀ i z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ x.P.L.U i → valAt' (u.ex z).left (x.P.L.U i) (f i) = G z * u.fr i z ^ l)
    (c : Fin N → ℂ) : Coords x b c f ↔ ∀ z, G z = ∑ k, c k * Th k z := by sorry
