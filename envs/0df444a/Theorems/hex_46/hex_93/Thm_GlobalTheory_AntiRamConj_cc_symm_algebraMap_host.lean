-- Prove2me | Theorems.hex_46.hex_93.Thm_GlobalTheory_AntiRamConj_cc_symm_algebraMap_host
-- name    : GlobalTheory.AntiRamConj.cc_symm_algebraMap_host
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:12:58.929777+00:00
-- url     : https://prove2.me/theorems/4693e2d2-37f2-5ba9-8f77-026e4d192f00
-- title:
--   Anti Ram Conj: cc symm algebra Map host
-- statement:
--   The Anti Ram Conj construction uses the cc symm algebra Map host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CcSymmAlgebraMapHost.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CcSymmAlgebraMapHost.lean#L69-L71

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped Pointwise
open GlobalTheory GlobalTheory.AntiRamConj

theorem GlobalTheory.AntiRamConj.cc_symm_algebraMap_host (D : D7) (x : D.host.E) :
    D.ntw.cc.symm (algebraMap D.host.E D.nd.Om x) = algebraMap D.host.E D.nd.Om (D.host.conj x) := by sorry
