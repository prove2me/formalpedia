-- Prove2me | Theorems.hex_20.hex_2b.Thm_GlobalTheory_T_parameter_height_lt_genus
-- name    : GlobalTheory.T.parameter_height_lt_genus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:07:34.971493+00:00
-- url     : https://prove2.me/theorems/202b2b05-95c3-5412-a386-a812aaa43f60
-- title:
--   T: parameter height lt genus
-- statement:
--   The T construction uses the parameter height lt genus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterHeightLtGenusStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterHeightLtGenusStatement.lean#L6-L7

import Mathlib
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterHeightLtGenus
import Definitions.hex_f3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPtsImp
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterHeightLtGenusStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.parameter_height_lt_genus : GlobalTheory.BigOn.AtPts fun Fm x _ i _ => ∀ (j : Fin (Fm.D x i).R.m) a, (GlobalTheory.ExpTie.parOf (Fm.L x i) j).h < ((Fm.D x i).host.g a : ℝ) := by sorry
