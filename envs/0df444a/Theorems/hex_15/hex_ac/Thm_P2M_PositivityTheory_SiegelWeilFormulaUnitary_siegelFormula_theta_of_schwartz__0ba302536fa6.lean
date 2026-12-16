-- Prove2me | Theorems.hex_15.hex_ac.Thm_P2M_PositivityTheory_SiegelWeilFormulaUnitary_siegelFormula_theta_of_schwartz__0ba302536fa6
-- name    : P2M_PositivityTheory_SiegelWeilFormulaUnitary_siegelFormula_theta_of_schwartz__0ba302536fa6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:07:12.742849+00:00
-- url     : https://prove2.me/theorems/15acf27a-4e5b-5b62-927b-46ad83eddc45
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Unitary siegel Formula theta of schwartz  0ba302536fa6: P2 M Positivity Theory Siegel Weil Formula Unitary siegel Formula theta of schwartz  0ba302536fa6
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Unitary siegel Formula theta of schwartz  0ba302536fa6 construction uses the P2 M Positivity Theory Siegel Weil Formula Unitary siegel Formula theta of schwartz  0ba302536fa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/SiegelFormulaSchwartz/SiegelFormulaThetaOfSchwartz.lean#L41-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/SiegelFormulaSchwartz/SiegelFormulaThetaOfSchwartz.lean#L41-L110

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_4a.hex_1b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilSiegelFormula_8ab34a23f7f69cc1
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSiegelParabolicConjDoubledCompact
import Definitions.hex_aa.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStandardUnitaryChartDoubledSpace
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartMemRationalIff
import Definitions.hex_55.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemDoublingSiegelParabolicIffChartMemSiegelUnn
import Definitions.hex_fb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumTransportSchwartzBruhatStandard
import Definitions.hex_c4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransportedSchrodingerStandardLeviAction
import Definitions.hex_92.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransportedSchrodingerSiegelUnipotentAction
import Definitions.hex_dd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylFormulaStandardUnitaryGroupWeilDatum
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_9b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsHeckeCharRestrictionEtaInv
import Definitions.hex_5f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelEqTsumSchrodingerFunction
import Definitions.hex_8e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CosetSumAlongMulEquivSubgroups
import Definitions.hex_06.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledFlatSectionEqTranslateStandardSection
import Definitions.hex_c3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhat
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilFockDoubledPairOfWeilAndIchino
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Definitions.hex_67.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionIntegrableAndContinuous
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsoluteThetaIntegralLeContinuousSeminormStatement
import Definitions.hex_6e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableThetaKernelWeilRangeStatement
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_21.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergentStatement
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSchwartzParabolicEquivariantStatement
import Definitions.hex_15.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSectionContinuousStatement
import Definitions.hex_cc.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSymmUnitaryChartStatement
import Definitions.hex_43.hex_4a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SiegelFormulaSchwartz_SiegelFormulaThetaOfSchwartz
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal Matrix Classical NNReal
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdelicU GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)

theorem P2M_PositivityTheory_SiegelWeilFormulaUnitary_siegelFormula_theta_of_schwartz__0ba302536fa6 : GlobalTheory.Published.WeilSiegelFormula →
    ∀ (D : D7) (A B : HSp D) (m : Measure (GA D B)), m.IsHaarMeasure → 1 ≤ A.rank →
    ∀ (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle) (ω : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)),
    IsWeilDatumO ψ (dblSp A) B 1 χ ω → ∀ f, IsThetaFunO ψ (dblSp A) B f → 2 * A.rank < B.rank →
    ∀ ν 𝓖, IsCovolOne (ratL B A) ν 𝓖 → LeftInv (siegelQ A) (swSection A B ν 𝓖 ω f) ∧
      ∀ g, CosetConv (siegel A) (GQ (dblSp A)) (swSection A B ν 𝓖 ω f) g ∧
        cosetSum (siegel A) (GQ (dblSp A)) (swSection A B ν 𝓖 ω f) g =
          ⨍ q, descend (GQ B) (fun h => thetaKO ω g h f) q ∂autMeasure B m := by sorry

alias «PositivityTheory».«SiegelWeilFormulaUnitary».«siegelFormula_theta_of_schwartz'» := P2M_PositivityTheory_SiegelWeilFormulaUnitary_siegelFormula_theta_of_schwartz__0ba302536fa6
