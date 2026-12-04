-- Prove2me | solution 1 for GlobalTheory.T.flag_further_term_independent_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:40:34.378929+00:00
-- url     : https://prove2.me/submissions/42b04112-fe1a-403d-9e40-36dd0af9178f

import Mathlib
import Definitions.hex_17.hex_88.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagFurtherTermIndependentStatement
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_0b.hex_05.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagFurtherTermIndependentStatementStatement
import Theorems.hex_21.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Num_flag_further_term_independent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.flag_further_term_independent | exact GlobalTheory.CompanionTheory.Ar.Num.flag_further_term_independent | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.flag_further_term_independent <;> assumption)
end _root_.GlobalTheory.T
