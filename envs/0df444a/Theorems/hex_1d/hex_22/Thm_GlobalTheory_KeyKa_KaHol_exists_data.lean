-- Prove2me | Theorems.hex_1d.hex_22.Thm_GlobalTheory_KeyKa_KaHol_exists_data
-- name    : GlobalTheory.KeyKa.KaHol.exists_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:19:15.273511+00:00
-- url     : https://prove2.me/theorems/1d22c076-3d4a-51bb-9f9c-1190bc6d993b
-- title:
--   Ka Hol: exists data
-- statement:
--   The Ka Hol construction uses the exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulInvariantLocallyHolomorphicPeriodMatrix.lean#L458-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulInvariantLocallyHolomorphicPeriodMatrix.lean#L458-L530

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
variable {g : ℕ}

theorem GlobalTheory.KeyKa.KaHol.exists_data (laws : Out.Laws) (hT : ThetaUnifAV) {n l d : ℕ} {a b : Fin g → ℂ} (hab : charHalf g a b)
    (hl : g * n < l) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ)
    (hal : ∀ m, (al m).transpose * al m = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    {F : Fin g → (Fin g → Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hF : ∀ i, HolFam (Key.phDom g) (F i))
    (hL : ∀ i, ∀ p ∈ Key.phDom g, IsLevel (per p) a b n (F i p))
    {W : Set (Fin g → Fin g → ℂ)} (hW : W ⊆ Key.phDom g)
    {z : (Fin g → Fin g → ℂ) → Fin d → Fin g → ℂ} (hz : DifferentiableOn ℂ z W)
    (hz0 : ∀ p ∈ W, ∀ e i, F i p (z p e) = 0) :
    ∃ (Th : ∀ j, Fin ((l - j * n) ^ g) → (Fin g → Fin g → ℂ) → (Fin g → ℂ) → ℂ)
      (m : (Fin g → Fin g → ℂ) → Fin g → ∀ j j', Matrix (Fin ((l - j * n) ^ g)) (Fin ((l - j' * n) ^ g)) ℂ)
      (lam : ℕ → (Fin g → Fin g → ℂ) → ℂ),
      (∀ p ∈ Key.phDom g, ∀ j ≤ g, LevB (per p) a b (l - j * n) (fun k => Th j k p)) ∧
      (∀ p ∈ Key.phDom g, AnMul (N := fun j => (l - j * n) ^ g) (fun i => F i p) (fun j k => Th j k p) (m p)) ∧
      (∀ j ≤ g, DifferentiableOn ℂ (lam j) (Key.phDom g)) ∧
      (∀ p ∈ Key.phDom g, ∀ (x : KeyIn ℂ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g), Wit x h u (per p) a b →
        ∀ j ≤ g, ∀ (bs : Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (la : ℂˣ),
          (∀ k, FnPw x u (bs k) (Th j (k.cast (by rw [h])) p)) → IsSquareDeterminantComparison x (l - j * n) (al (l - j * n)) bs la →
          (la : ℂ) = lam j p) ∧
      (∀ r c, DifferentiableOn ℂ (fun p => kosD (N := fun j => (l - j * n) ^ g) (m p)
        (evAn (N := fun j => (l - j * n) ^ g) (fun j k => Th j k p) (z p)) r c) W) ∧
      ∀ p ∈ W, IsCx kdeg (kosD (N := fun j => (l - j * n) ^ g) (m p)
        (evAn (N := fun j => (l - j * n) ^ g) (fun j k => Th j k p) (z p))) := by sorry
