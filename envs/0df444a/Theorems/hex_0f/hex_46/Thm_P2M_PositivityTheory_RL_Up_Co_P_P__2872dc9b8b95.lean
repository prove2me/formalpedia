-- Prove2me | Theorems.hex_0f.hex_46.Thm_P2M_PositivityTheory_RL_Up_Co_P_P__2872dc9b8b95
-- name    : P2M_PositivityTheory_RL_Up_Co_P_P__2872dc9b8b95
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T21:00:24.626154+00:00
-- url     : https://prove2.me/theorems/0f466e88-f67c-547d-9499-e45627ecd1a1
-- title:
--   P2 M Positivity Theory RL Up Co P P  2872dc9b8b95: P2 M Positivity Theory RL Up Co P P  2872dc9b8b95
-- statement:
--   The P2 M Positivity Theory RL Up Co P P  2872dc9b8b95 construction uses the P2 M Positivity Theory RL Up Co P P  2872dc9b8b95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieE.lean#L97-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieE.lean#L97-L97

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_76.hex_c2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieD
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open PositivityTheory.RL.Up.Co
variable {l : Type} [Fintype l] (c : Co F κ l)

theorem P2M_PositivityTheory_RL_Up_Co_P_P__2872dc9b8b95 (f : SInf F κ) : c.P (c.P' f) = f := by sorry

alias «PositivityTheory».«RL».«Up».«Co».«P_P'» := P2M_PositivityTheory_RL_Up_Co_P_P__2872dc9b8b95
