-- Prove2me | solution 2 for GlobalTheory.T.eventually_adelicGLProjections_finite_near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:20:25.5256+00:00
-- url     : https://prove2.me/submissions/5a5c2556-71b2-463b-860c-ebb7385958a9

import Mathlib
import Definitions.hex_9c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyAdelicGLProjectionsFiniteNearOne
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_47.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyAdelicGLProjectionsFiniteNearOneStatement
import Theorems.hex_09.hex_ab.Thm_GlobalTheory_SchurExt_eventually_prS_prO_finGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))) (V V' : Set (GL (Fin a) (Af E))), V ∈ 𝓝 (1 : GL (Fin a) (Af E)) → V' ∈ 𝓝 (1 : GL (Fin a) (Af E)) → ∀ᶠ k in 𝓝 (1 : GL (Fin a) (Af E)), (∃ k' ∈ V, prS S a (finGL E a k) = finGL E a k') ∧ ∃ k'' ∈ V', prO S a (finGL E a k) = finGL E a k'' := by
  first | (exact @GlobalTheory.SchurExt.eventually_prS_prO_finGL) | (exact GlobalTheory.SchurExt.eventually_prS_prO_finGL) | (intros; apply GlobalTheory.SchurExt.eventually_prS_prO_finGL <;> assumption)
end _root_.GlobalTheory.T
