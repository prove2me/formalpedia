-- Prove2me | solution 1 for GlobalTheory.T.blochKatoCharactersTypePrime_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:26:37.498247+00:00
-- url     : https://prove2.me/submissions/060b7b19-4c14-44bd-9477-4a78586125ea

import Mathlib
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoCharactersTypePrimeProof
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoCharactersTypePrimeProofStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_f4.hex_64.Thm_GlobalTheory_Pass_HfCharStep_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : StepHfChar := by
  first | exact @GlobalTheory.Pass.HfCharStep.main | exact GlobalTheory.Pass.HfCharStep.main | (intros; apply GlobalTheory.Pass.HfCharStep.main <;> assumption)
end _root_.GlobalTheory.T
