-- Prove2me | solution 1 for GlobalTheory.AntiRamConj.host_conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:04:24.192193+00:00
-- url     : https://prove2.me/submissions/4db4e219-9d44-460e-8141-e0ce5eb76602

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply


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
namespace GlobalTheory.AntiRamConj
theorem _root_.solution (D : D7) (x : D.host.E) : D.host.conj (D.host.conj x) = x := by
  let φ : D.host.E →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  have h := fun y => D.host.conjE_apply φ y
  exact (h _).trans ((congrArg (starRingEnd ℂ) (h x)).trans (Complex.conj_conj _))
end GlobalTheory.AntiRamConj
