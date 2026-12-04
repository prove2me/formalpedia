-- Prove2me | Theorems.hex_45.hex_9e.Thm_GlobalTheory_KeyKa_KaHol_exists_degree
-- name    : GlobalTheory.KeyKa.KaHol.exists_degree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:35:56.930321+00:00
-- url     : https://prove2.me/theorems/459e7adb-f57b-576b-8091-8fe8c734b217
-- title:
--   Ka Hol: exists degree
-- statement:
--   The Ka Hol construction uses the exists degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulInvariantLocallyHolomorphicPeriodMatrix.lean#L210-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulInvariantLocallyHolomorphicPeriodMatrix.lean#L210-L276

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
variable (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) {τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ} {a b : Fin x.P.g → ℂ}
  {n d : ℕ} {s : Fin x.P.g → RR x n} {F : Fin x.P.g → (Fin x.P.g → ℂ) → ℂ} {z : Fin d → Fin x.P.g → ℂ}
  {ch : Fin d → x.P.L.ι}

theorem GlobalTheory.KeyKa.KaHol.exists_degree (laws : Out.Laws) (hT : ThetaUnifAV) (hab : charHalf x.P.g a b) (hW : Wit x rfl u τ a b)
    {l : ℕ} (hn : 1 ≤ n) (hl : x.P.g * n < l) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ)
    (hal : ∀ m, (al m).transpose * al m = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hF : ∀ i, IsLevel τ a b n (F i) ∧ FnPw x u (s i) (F i)) (hE : EtZ x s (fun e => u.ex (z e)) ch)
    (Th : ∀ j, Fin ((l - j * n) ^ x.P.g) → (Fin x.P.g → ℂ) → ℂ) (hTh : ∀ j ≤ x.P.g, LevB τ a b (l - j * n) (Th j))
    (m) (hm : AnMul (N := fun j => (l - j * n) ^ x.P.g) F Th m) (lam : ℕ → ℂ)
    (hlam : ∀ j ≤ x.P.g, ∀ (bs : Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (la : ℂˣ),
      (∀ k, FnPw x u (bs k) (Th j k)) → IsSquareDeterminantComparison x (l - j * n) (al (l - j * n)) bs la → (la : ℂ) = lam j)
    (U : ℂˣ) (hU : (U : ℂ) = ∏ e, u.fr (ch e) (z e)) :
    ∃ (bs : ∀ j, Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (t : ℂˣ) (la : ℕ → ℂˣ),
      (∀ j ≤ x.P.g, IsBasis x (bs j) ∧ IsSquareDeterminantComparison x (l - j * n) (al (l - j * n)) (bs j) (la j)) ∧
      (∀ j ≤ x.P.g, (la j : ℂ) = lam j) ∧
      KosVal x l s (fun e => u.ex (z e)) ch bs (t * U ^ (2 * l) : ℂˣ) ∧
      TorsSq kdeg (kosD (N := fun j => (l - j * n) ^ x.P.g) m (evAn (N := fun j => (l - j * n) ^ x.P.g) Th z)) (t : ℂ) := by sorry
