-- Prove2me | Theorems.hex_28.hex_3d.Thm_GlobalTheory_EtaVal_phiC_le_nval_of_lies
-- name    : GlobalTheory.EtaVal.phiC_le_nval_of_lies
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:23:37.902513+00:00
-- url     : https://prove2.me/theorems/283d76d6-3339-59d4-b3d7-613c8559a254
-- title:
--   Eta Val: phi C le nval of lies
-- statement:
--   The Eta Val construction uses the phi C le nval of lies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/PhiCLeNormalizedValuationProductFormAlgebraic.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/PhiCLeNormalizedValuationProductFormAlgebraic.lean#L88-L97

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_8f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaProductRuleValueEqProductFormOfTestRing
import Definitions.hex_a9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DegenerationDataAtModelPointOfUniformisationStatement
import Definitions.hex_2e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_FiniteExtensionRamificationEmbeddingStatement
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodFormStatement
import Definitions.hex_6f.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_IntegralThetaSectionExistsAndBaseChangeStatement
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PhiCSmulPullStatement
import Definitions.hex_17.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CardMulPhiLeValuationProductFormStatement
import Definitions.hex_53.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_LogbNormUniformizerNormalisationStatement
import Definitions.hex_38.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PhiCLeNormalizedValuationProductFormAlgebraic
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EtaVal

theorem GlobalTheory.EtaVal.phiC_le_nval_of_lies :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (la : HeightOneSpectrum (𝓞 c.F)) (Tw : PointsOfFlagModel.Tower (Formalism.MainNotions.WeightAlgebra.resCh la) Xo c), PointsOfFlagModel.TowerAt Tw → ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (y : IntFr Xo c T io) (z : PointsOfFlagModel.Pt Tw .yy), OverLa la T.V io e → y.IsAlg → LiesOverBaseChange la Tw T io y z → ∀ (cj : E → E), (∀ a, cj a = IsCMField.complexConj E a) → ∃ (A : DatAt (Tw.Y z.1) z.2.2.1) (bA : Formalism.MainNotions.ModuliIntegralCharts.SymB cj A.Ylat), (∀ a b, (bA : _ →ₗ[ℤ] _ →ₗ[ℤ] ℝ) a b = A.beta a b) ∧ ∀ (R : ℕ), Odd R → 1 < R → ∀ (J : Type) [Fintype J] (n : ℕ) (cf : J → ℤ) (xs : J → Fin n → LatMod Dw (R ^ 4)) (f : Rul Xo c), GlobalTheory.EtaAn.Spans xs → IsEtaRule Xo c R cf xs f → ((((Nat.card (LevGrp Dw (R ^ 4)) : ℝ) / (R : ℝ) ^ 4 * (Formalism.BasicNotions.eWL c.F la * Formalism.MainNotions.ModuliIntegralCharts.phiC cj bA) : ℝ)) : EReal) ≤ nval T.V e (evI y f) := by sorry
