-- Prove2me | Theorems.hex_38.hex_8c.Thm_GlobalTheory_TypeAsm_gap_hypothesis_of_kernel_bound_large_constant
-- name    : GlobalTheory.TypeAsm.gap_hypothesis_of_kernel_bound_large_constant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:48:20.367083+00:00
-- url     : https://prove2.me/theorems/388cd9e3-2217-5b75-ad8e-20fbeaadace2
-- title:
--   Type Asm: gap hypothesis of kernel bound large constant
-- statement:
--   The Type Asm construction uses the gap hypothesis of kernel bound large constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GapHypothesisOfLargenessConstantGe.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GapHypothesisOfLargenessConstantGe.lean#L9-L41

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapHypothesisOfLargenessConstantGe
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm
open Formalism.BasicNotions

theorem GlobalTheory.TypeAsm.gap_hypothesis_of_kernel_bound_large_constant {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cw cT CT C0 : ℝ} (hCl : 1801 ≤ Cl)
    (h : Formalism.MainNotions.NonGenericAndKTwoTheorems.KTwoHypotheses D large₂ C' Cl Cg cb Cw cT CT C0) : Formalism.L2.SG.ConcreteSettingExists.GapHyp D := by sorry
