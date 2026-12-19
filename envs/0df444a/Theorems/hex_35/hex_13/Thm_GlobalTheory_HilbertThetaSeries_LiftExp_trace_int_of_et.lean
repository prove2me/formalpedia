-- Prove2me | Theorems.hex_35.hex_13.Thm_GlobalTheory_HilbertThetaSeries_LiftExp_trace_int_of_et
-- name    : GlobalTheory.HilbertThetaSeries.LiftExp.trace_int_of_et
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:27:12.251229+00:00
-- url     : https://prove2.me/theorems/35136046-ddd3-53d2-99e9-612b1a770479
-- title:
--   Lift Exp: trace int of et
-- statement:
--   The Lift Exp construction uses the trace int of et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsAdelicFourierExpansionOfLift.lean#L86-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsAdelicFourierExpansionOfLift.lean#L86-L95

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ConstEqZero
import Definitions.hex_62.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_MaximalCompactGL2FiniteAdeleCharacterization
import Definitions.hex_53.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_CountSpanInt
import Definitions.hex_ad.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HasQExpansionAffineTranslateCoeff
import Definitions.hex_7a.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_FinSupp
import Definitions.hex_ba.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsAdelicFourierExpansionOfLift
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LiftExp
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.LiftExp.trace_int_of_et {x : F} (h : et x = 1) : ∃ n : ℤ, Algebra.trace ℚ F x = n := by sorry
