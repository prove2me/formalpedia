-- Prove2me | Theorems.hex_1d.hex_9e.Thm_P2M_PositivityTheory_Rg_BcB_CG_HeckeFubiniEvaluationDefect_one_mem_GLs__1cb1acab3455
-- name    : P2M_PositivityTheory_Rg_BcB_CG_HeckeFubiniEvaluationDefect_one_mem_GLs__1cb1acab3455
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:03:41.963933+00:00
-- url     : https://prove2.me/theorems/1d9e8012-9527-54cb-9f1d-27af695d2db5
-- title:
--   P2 M Positivity Theory Rg Bc B CG Hecke Fubini Evaluation Defect one mem GLs  1cb1acab3455: P2 M Positivity Theory Rg Bc B CG Hecke Fubini Evaluation Defect one mem GLs  1cb1acab3455
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Hecke Fubini Evaluation Defect one mem GLs  1cb1acab3455 construction uses the P2 M Positivity Theory Rg Bc B CG Hecke Fubini Evaluation Defect one mem GLs  1cb1acab3455 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfEx.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfEx.lean#L97-L98

import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
import Definitions.hex_5a.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset NumberField GlobalTheory.CuspRep
open PositivityTheory.RgBcC.Bridge PositivityTheory.Rg.BcB.CG.InfiniteConvergence
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.HeckeFubiniEvaluationDefect

theorem P2M_PositivityTheory_Rg_BcB_CG_HeckeFubiniEvaluationDefect_one_mem_GLs__1cb1acab3455 {a : ℕ} : (1 : Matrix (Fin a) (Fin a) ℂ) ∈ PositivityTheory.RgBcC.GLs a := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«HeckeFubiniEvaluationDefect».«one_mem_GLs'» := P2M_PositivityTheory_Rg_BcB_CG_HeckeFubiniEvaluationDefect_one_mem_GLs__1cb1acab3455
