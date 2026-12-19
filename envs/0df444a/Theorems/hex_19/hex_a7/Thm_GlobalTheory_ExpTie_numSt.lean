-- Prove2me | Theorems.hex_19.hex_a7.Thm_GlobalTheory_ExpTie_numSt
-- name    : GlobalTheory.ExpTie.numSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:20:08.94177+00:00
-- url     : https://prove2.me/theorems/19a7fb3a-4236-5dfd-99b2-d8908a711b2a
-- title:
--   Exp Tie: num St
-- statement:
--   The Exp Tie construction uses the num St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NumSt.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NumSt.lean#L21-L32

import Mathlib
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_f3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPtsImp
import Definitions.hex_e5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterHypothesisAllPointsStatement
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPointsStatement
import Definitions.hex_72.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPointsBoundStatement
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterHeightLtGenusStatement
import Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaPrimeAllPointsStatement
import Definitions.hex_e6.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLambdaShiftNonnegStatement
import Definitions.hex_de.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumSt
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn
open GlobalTheory GlobalTheory.ExpTie

theorem GlobalTheory.ExpTie.numSt : NumSt := by sorry
