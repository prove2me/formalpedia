-- Prove2me | solution 1 for GlobalTheory.T.weil_schwartz_parabolic_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:20:12.619656+00:00
-- url     : https://prove2.me/submissions/fbcc0c73-8462-44c3-9410-0191512373ca

import Mathlib
import Definitions.hex_ff.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSchwartzParabolicEquivariant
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
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSchwartzParabolicEquivariantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_38.hex_cb.Thm_GlobalTheory_CompanionTheory_WeilLaw_weil_parabolic_law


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle) (θ : InfFam D) (V : HSp D)
    (μ : Measure (Mx D V.rank n)) (ω : G D n →* Module.End ℂ (schwartzA θ V.rank n)),
    IsWeilSch ψ χ θ V μ ω → ∀ (Φ : schwartzA θ V.rank n),
    ∀ p ∈ P D n, ∀ a : GL (Fin n) (AE D), blkA (mat p) = a.1 → ∀ g,
      (ω (p * g) Φ).1 0 = (χ (Matrix.GeneralLinearGroup.det a) : ℂ) *
        npow (absA D (Matrix.GeneralLinearGroup.det a)) (s0 V n + (n : ℂ) / 2) * (ω g Φ).1 0 := by
  first | exact @GlobalTheory.CompanionTheory.WeilLaw.weil_parabolic_law | exact GlobalTheory.CompanionTheory.WeilLaw.weil_parabolic_law | (intros; apply GlobalTheory.CompanionTheory.WeilLaw.weil_parabolic_law <;> assumption)
end _root_.GlobalTheory.T
