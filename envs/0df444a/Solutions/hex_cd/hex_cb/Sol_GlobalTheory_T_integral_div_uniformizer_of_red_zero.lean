-- Prove2me | solution 1 for GlobalTheory.T.integral_div_uniformizer_of_red_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:30:47.266211+00:00
-- url     : https://prove2.me/submissions/804e7031-41d7-4f83-9f5c-bc0ebc635196

import Mathlib
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Theorems.hex_f6.hex_e3.Thm_GlobalTheory_TypePrimeUnif_intAt_div_qOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Fields) (Pr : Primes X), X.Ok → Pr.Ok → ∀ w ∈ Pr.vGs, ∀ a : X.E, IntAt w a → redP w a = 0 → IntAt w (a / (qOf w : X.E)) := by
  first | exact @GlobalTheory.TypePrimeUnif.intAt_div_qOf | exact GlobalTheory.TypePrimeUnif.intAt_div_qOf | (intros; apply GlobalTheory.TypePrimeUnif.intAt_div_qOf <;> assumption)
end _root_.GlobalTheory.T
