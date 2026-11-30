-- Prove2me | Theorems.hex_27.hex_12.Thm_GlobalTheory_DoublingPos_exists_coeff_ne_zero
-- name    : GlobalTheory.DoublingPos.exists_coeff_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:06:34.124358+00:00
-- url     : https://prove2.me/theorems/27121b74-a2f5-5321-861d-6b25caec352f
-- title:
--   Doubling Pos: exists coeff ne zero
-- statement:
--   The Doubling Pos construction uses the exists coeff ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoublingIntegralJointHarmonicPos.lean#L165-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoublingIntegralJointHarmonicPos.lean#L165-L244

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_1c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticOnNhdOrbitPolStatement
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_d6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerExpJointHarmPosStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_c1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirCentralAndOnHighestWeightStatement
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjectorStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPair
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_d3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExpStatement
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairKEquivariantOfLieAlgebraCompatStatement
import Definitions.hex_ce.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingCoefficientsVanishOfOneVanishesStatement
import Definitions.hex_68.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfPositiveCoeffOrthogonalEmbeddingsStatement
import Definitions.hex_07.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjointStatement
import Definitions.hex_d7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerEqOfIrreducibleStatement
import Definitions.hex_12.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEqStatement
import Definitions.hex_cf.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerCoeffEqOfIsometricAnalyticModulesStatement
import Definitions.hex_5f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingIntegralJointHarmonicPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MeasureTheory Matrix
open GlobalTheory.RealPar.KStabLie
noncomputable section
open GlobalTheory GlobalTheory.DoublingPos
variable {p q r s : ℕ}

theorem GlobalTheory.DoublingPos.exists_coeff_ne_zero (hn : 1 ≤ p + q) (T : GrpData p q) (π₁ π₂ : URep T) (M₁ M₂ : GKMod p q)
    (j₁ : M₁.V →ₗ[ℂ] π₁.H) (j₂ : M₂.V →ₗ[ℂ] π₂.H) (hj₂ : Function.Injective j₂)
    (hd₁ : ∀ Y ∈ upq p q, ∀ x, HasDerivAt (fun t : ℝ => π₁.π (T.expt (t • Y)) (j₁ x)) (j₁ (M₁.act Y x)) 0)
    (hd₂ : ∀ Y ∈ upq p q, ∀ x, HasDerivAt (fun t : ℝ => π₂.π (T.expt (t • Y)) (j₂ x)) (j₂ (M₂.act Y x)) 0)
    {μ : Ix p q → ℚ} {v₁ : M₁.V} {v₂ : M₂.V} (h₁ : IsHW M₁.act μ v₁) (h₂ : IsHW M₂.act μ v₂)
    (hv₁ : j₁ v₁ ≠ 0) (N₁ : Submodule ℂ M₁.V) (hN : v₁ ∈ N₁) (hNK : KStable M₁.act N₁)
    (hp₁ : ∀ Y ∈ pR p q, ∀ w ∈ N₁, (inner ℂ (j₁ w) (π₁.π (T.expt Y) (j₁ w))).im = 0 ∧
      0 ≤ (inner ℂ (j₁ w) (π₁.π (T.expt Y) (j₁ w))).re)
    (hp₂ : ∀ Y ∈ pR p q, ∀ w, OfType M₂.act μ w → (inner ℂ (j₂ w) (π₂.π (T.expt Y) (j₂ w))).im = 0 ∧
      0 ≤ (inner ℂ (j₂ w) (π₂.π (T.expt Y) (j₂ w))).re)
    (hi : Integrable (fun g => inner ℂ (j₂ v₂) (π₂.π g (j₂ v₂))) T.haar) :
    ¬ ∀ z : π₁.H, ∫ g, inner ℂ z (π₁.π g (j₁ v₁)) * star (inner ℂ (j₂ v₂) (π₂.π g (j₂ v₂))) ∂T.haar = 0 := by sorry
