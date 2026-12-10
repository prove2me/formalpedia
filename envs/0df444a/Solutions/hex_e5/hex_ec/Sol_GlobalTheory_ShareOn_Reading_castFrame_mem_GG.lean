-- Prove2me | solution 1 for GlobalTheory.ShareOn.Reading.castFrame_mem_GG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:49:10.766962+00:00
-- url     : https://prove2.me/submissions/cf253aac-bf26-48a0-8c02-999238d6a60b

import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_bf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpA
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CuspFormFamiliesComplexCombinationOfReadings
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_CoefFnEqZeroOfNotPos
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GamAtOfLawsCore
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_6a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GramXiEqOfLawsFull
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_bd.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MSTypP
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
import Definitions.hex_be.hex_37.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_StrLeStrAddTwo
import Definitions.hex_98.hex_63.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ParabolicAtStandardWeylElement
import Definitions.hex_f9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtEmbedding
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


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
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.Reading
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
namespace GlobalTheory.ShareOn.Reading
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Ψ Ψ' : Finset (E →+* ℂ)}
    (hΨ : Ψ = Ψ') (G : Matrix (Fin r) (Fin r) E) (p0 : ℕ) (x : Frame Ψ r) :
    castFrame hΨ x ∈ GG Ψ' G p0 ↔ x ∈ GG Ψ G p0 := by
  subst hΨ; rfl
end GlobalTheory.ShareOn.Reading
