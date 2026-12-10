-- Prove2me | Theorems.hex_36.hex_f4.Thm_GlobalTheory_CompanionTheory_ThetaAutoPf_l2_word_tendsto
-- name    : GlobalTheory.CompanionTheory.ThetaAutoPf.l2_word_tendsto
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:44:42.56527+00:00
-- url     : https://prove2.me/theorems/36f46834-5871-57d9-abec-e217750f311b
-- title:
--   Theta Auto Pf: l2 word tendsto
-- statement:
--   The Theta Auto Pf construction uses the l2 word tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaAutomorphicOfConvergence.lean#L118-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaAutomorphicOfConvergence.lean#L118-L186

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AbsThetaIntegralLeSobolevSeminormStatement
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableThetaKernelWeilRange
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevSeminormWeilThetaPolynomialInHeight
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelMulConjCuspFormIntegrableOn
import Definitions.hex_e8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDetRoot
import Definitions.hex_5d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSobolevBoundThetaPointwise
import Definitions.hex_99.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaSobolevSeminormSubTendstoZeroOfWordsUnif
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumDoubledOfSchrodingerFormulas
import Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousWeilSchrodingerStandardUnnEvalZero
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelEqTsumSchrodingerFunctionStatement
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartMemRationalIffStatement
import Definitions.hex_38.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaAutomorphicOfConvergence
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Topology Filter GlobalTheory.Size
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaAutoPf
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}

theorem GlobalTheory.CompanionTheory.ThetaAutoPf.l2_word_tendsto (hom : IsWeilDatumO ψ S T χS χT om) (hθ : IsInfFam θ) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
    (hμ : IsCovolOne (ratL T S) μ 𝓕) (l : List (D.what₂.Tau × Fin T.rank × Fin S.rank × Bool)) :
    ∀ f, IsThetaFunO ψ S T f →
      Tendsto (fun x : GA D S => l2O μ 𝓕 (wordAct (heisDer ψ θ) l (om (x, 1) f - f))) (𝓝 1) (𝓝 0) := by sorry
