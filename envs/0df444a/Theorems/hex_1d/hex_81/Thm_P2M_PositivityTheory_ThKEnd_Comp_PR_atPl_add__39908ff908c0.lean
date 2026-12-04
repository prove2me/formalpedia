-- Prove2me | Theorems.hex_1d.hex_81.Thm_P2M_PositivityTheory_ThKEnd_Comp_PR_atPl_add__39908ff908c0
-- name    : P2M_PositivityTheory_ThKEnd_Comp_PR_atPl_add__39908ff908c0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:26.069478+00:00
-- url     : https://prove2.me/theorems/1d8104a0-424f-5251-b8c8-e9ec39c2becb
-- title:
--   P2 M Positivity Theory Th KEnd Comp PR at Pl add  39908ff908c0: P2 M Positivity Theory Th KEnd Comp PR at Pl add  39908ff908c0
-- statement:
--   The P2 M Positivity Theory Th KEnd Comp PR at Pl add  39908ff908c0 construction uses the P2 M Positivity Theory Th KEnd Comp PR at Pl add  39908ff908c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/PolRange.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/PolRange.lean#L22-L23

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanAdeleCMPrescribedEmbeddingValue
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVariableMultiplicationMemSpanHeisenbergOpera
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorMvPolynomialSubmoduleEqTopOfOneMulX
import Definitions.hex_97.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorISignatureConjApplyOne
import Definitions.hex_14.hex_71.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_PolRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp PositivityTheory.ThKEnd.Comp.PR
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

theorem P2M_PositivityTheory_ThKEnd_Comp_PR_atPl_add__39908ff908c0 (w : ι) (L L' : Module.End ℂ (V w)) : atPl w (L + L') = atPl w L + atPl w L' := by sorry

alias «PositivityTheory».«ThKEnd».«Comp».«PR».«atPl_add'» := P2M_PositivityTheory_ThKEnd_Comp_PR_atPl_add__39908ff908c0
