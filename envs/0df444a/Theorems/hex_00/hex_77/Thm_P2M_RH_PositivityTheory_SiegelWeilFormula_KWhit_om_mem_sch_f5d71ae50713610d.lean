-- Prove2me | Theorems.hex_00.hex_77.Thm_P2M_RH_PositivityTheory_SiegelWeilFormula_KWhit_om_mem_sch_f5d71ae50713610d
-- name    : P2M_RH_PositivityTheory_SiegelWeilFormula_KWhit_om_mem_sch_f5d71ae50713610d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:25:05.446732+00:00
-- url     : https://prove2.me/theorems/007730a9-0b65-5b07-a8ce-070a3fd782be
-- title:
--   P2 M RH Positivity Theory Siegel Weil Formula KWhit om mem sch f5d71ae50713610d: P2 M RH Positivity Theory Siegel Weil Formula KWhit om mem sch f5d71ae50713610d
-- statement:
--   The P2 M RH Positivity Theory Siegel Weil Formula KWhit om mem sch f5d71ae50713610d construction uses the P2 M RH Positivity Theory Siegel Weil Formula KWhit om mem sch f5d71ae50713610d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/GramZeroLeft.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/GramZeroLeft.lean#L15-L16

import Definitions.hex_79.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_WhitKOfSteps
import Definitions.hex_55.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_GramZeroLeft
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_RH_PositivityTheory_SiegelWeilFormula_KWhit_om_mem_sch_f5d71ae50713610d (d : SD σ) (x : d.G) {Φ : d.Fn} (hΦ : Φ ∈ d.sch) : d.om x Φ ∈ d.sch := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KWhit».«om_mem_sch» := P2M_RH_PositivityTheory_SiegelWeilFormula_KWhit_om_mem_sch_f5d71ae50713610d
