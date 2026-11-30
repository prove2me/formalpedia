-- Prove2me | solution 1 for GlobalTheory.KeyKa.KaHol.exists_simpleZeros
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:24:05.265141+00:00
-- url     : https://prove2.me/submissions/8e2c3f20-fe07-41c1-bf82-c55a9cfec243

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
import Theorems.hex_81.hex_42.Thm_GlobalTheory_KeyKa_KaHol_simpleZeros_of_etZ
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_85.hex_d8.Thm_GlobalTheory_T_lineBundlePow_sections_eq_theta_level
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.KeyKa.KaHol
theorem _root_.solution (hT : ThetaUnifAV) {g n l l' : ℕ} {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ}
    {a b : Fin g → ℂ} (hab : charHalf g a b) {τ : Matrix (Fin g) (Fin g) ℂ}
    (x : KeyIn ℂ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g) (hW : Wit x h u τ a b)
    (s : Fin x.P.g → RR x n) (κ : ℂˣ) (hk : KaVal x n l l' al s κ) :
    ∃ (F : Fin g → (Fin g → ℂ) → ℂ) (z : Fin (g.factorial * n ^ g) → Fin g → ℂ),
      (∀ i, IsLevel τ a b n (F i)) ∧ SimpleZeros τ F z := by
  subst h
  obtain ⟨q, ch, -, -, -, -, -, -, -, hE, -⟩ := hk
  choose F hF hs using fun i => ((GlobalTheory.T.lineBundlePow_sections_eq_theta_level hT _ x rfl u τ a b n hab hW).1 (s i)).exists
  choose z hz using fun e => u.ex_onto (q e)
  obtain rfl : q = fun e => u.ex (z e) := funext fun e => (hz e).symm
  exact ⟨F, z, hF, simpleZeros_of_etZ x u hT hW (fun i => ⟨(hF i).1, hs i⟩) hE⟩
end GlobalTheory.KeyKa.KaHol
