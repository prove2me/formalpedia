-- Prove2me | solution 2 for GlobalTheory.T.adm7_elementDenominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:14:11.152049+00:00
-- url     : https://prove2.me/submissions/d578ec5f-120c-472b-a28d-5fdb24cdf583

import Mathlib
import Definitions.hex_d2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ElementDenominatorAdm7
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_72.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ElementDenominatorAdm7Statement
import Theorems.hex_95.hex_53.Thm_GlobalTheory_elementDenominator_adm7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.ElementDenominator.adm7 D := by
  first | exact @GlobalTheory.elementDenominator_adm7 | exact GlobalTheory.elementDenominator_adm7 | (intros; apply GlobalTheory.elementDenominator_adm7 <;> assumption)
end _root_.GlobalTheory.T
