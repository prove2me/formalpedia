-- Prove2me | Theorems.hex_42.hex_40.Thm_P2M_GlobalTheory_CoefWtLine_natW_antitone__bf556a39d4e9
-- name    : P2M_GlobalTheory_CoefWtLine_natW_antitone__bf556a39d4e9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:42.434842+00:00
-- url     : https://prove2.me/theorems/4240ccb3-7a6d-573e-aed9-34e3f7d797e7
-- title:
--   P2 M Global Theory Coef Wt Line nat W antitone  bf556a39d4e9: P2 M Global Theory Coef Wt Line nat W antitone  bf556a39d4e9
-- statement:
--   The P2 M Global Theory Coef Wt Line nat W antitone  bf556a39d4e9 construction uses the P2 M Global Theory Coef Wt Line nat W antitone  bf556a39d4e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSpaceCoefficientSpaceEqExtremalTensorLine.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSpaceCoefficientSpaceEqExtremalTensorLine.lean#L65-L66

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualWeylHighestWeightSpaceLineField
import Definitions.hex_f7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceCoefficientSpaceEqExtremalTensorLine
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
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory GlobalTheory.CoefWtLine
open Formalism.GradedWeylDivisibility

theorem P2M_GlobalTheory_CoefWtLine_natW_antitone__bf556a39d4e9 {n : ℕ} (l : DomWeight n) : Antitone l.natW := by sorry

alias «GlobalTheory».«CoefWtLine».«natW_antitone'» := P2M_GlobalTheory_CoefWtLine_natW_antitone__bf556a39d4e9
