-- Prove2me | solution 1 for GlobalTheory.DoublingPos.doubling_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:37:55.101243+00:00
-- url     : https://prove2.me/submissions/f69aa744-47f8-4175-9033-28569ba3d5df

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
import Theorems.hex_45.hex_93.Thm_GlobalTheory_DoublingPos_main_gen
import Theorems.hex_f4.hex_5a.Thm_GlobalTheory_DoublingPos_gapGt_mono
import Theorems.hex_61.hex_22.Thm_GlobalTheory_CasimirNumber_casimir_number_identity
import Theorems.hex_54.hex_eb.Thm_GlobalTheory_T_lowestKTypes_jointHarmonicShape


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
variable {T0 : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q} {T2 : GrpData r s}
namespace GlobalTheory.DoublingPos
theorem _root_.solution : ∀ X : ProvA, admH1 X → admH2 X → DiscreteSeriesBlattner X → DiscreteSeriesPositivity X → admQ5 X → CoverHaarIntegration X → admQ7 →
    admQ8 → ArchimedeanRallisFirst X := by
  intro X _ H2 DS1 DualityBasisChange Q5 Q6 Q7 Q8
  constructor
  · rintro t al be ga de ⟨hA, hG⟩
    obtain ⟨⟨h1, h2, -⟩, h3, -⟩ := GlobalTheory.T.lowestKTypes_jointHarmonicShape t al be ga de hA
    have h4 := (GlobalTheory.CasimirNumber.casimir_number_identity t al be ga de hA).1
    have e1 : al.length + be.length + (ga.length + de.length) =
      al.length + be.length + ga.length + de.length := by omega
    have e2 : al.length + de.length + t + (ga.length + be.length) =
      al.length + be.length + ga.length + de.length + t := by omega
    refine main_gen X H2 DS1 DualityBasisChange Q5 Q6 Q7 Q8 _ _ (by have := hA.2.1; omega) h1 h2 h3 ?_
      (gapGt_mono e1 hG.1) ?_
    · unfold rangeOfSeventhSum
      rw [e1]
      exact hG.2.2
    · rw [e1, e2, h4]
      push_cast
      ring
  · rintro t al be ga de ⟨hA, hG⟩
    obtain ⟨⟨h1, -, h2⟩, -, h3⟩ := GlobalTheory.T.lowestKTypes_jointHarmonicShape t al be ga de hA
    obtain ⟨h4, h5⟩ := GlobalTheory.CasimirNumber.casimir_number_identity t al be ga de hA
    have e1 : al.length + be.length + (ga.length + de.length) =
      al.length + be.length + ga.length + de.length := by omega
    have e2 : al.length + de.length + (ga.length + be.length + t) =
      al.length + be.length + ga.length + de.length + t := by omega
    refine main_gen X H2 DS1 DualityBasisChange Q5 Q6 Q7 Q8 _ _ (by have := hA.2.1; omega) h1 h2 h3 ?_
      (gapGt_mono e1 hG.1) ?_
    · unfold rangeOfSeventhSum
      rw [e1]
      exact hG.2.2
    · rw [e1, e2, h5, h4]
      push_cast
      ring
end GlobalTheory.DoublingPos
