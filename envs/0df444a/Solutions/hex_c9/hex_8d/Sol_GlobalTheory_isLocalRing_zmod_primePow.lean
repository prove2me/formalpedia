-- Prove2me | solution 1 for GlobalTheory.isLocalRing_zmod_primePow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:15:26.517681+00:00
-- url     : https://prove2.me/submissions/ec7fbd82-341a-4809-9c72-2e5642996378

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (l b : ℕ) [Fact l.Prime] (hb : b ≠ 0) : IsLocalRing (ZMod (l ^ b)) := by
  have : Fact (1 < l ^ b) := ⟨Nat.one_lt_pow hb (Fact.out : l.Prime).one_lt⟩
  exact IsLocalRing.of_surjective' (PadicInt.toZModPow (p := l) b) (ZMod.ringHom_surjective _)
end GlobalTheory
