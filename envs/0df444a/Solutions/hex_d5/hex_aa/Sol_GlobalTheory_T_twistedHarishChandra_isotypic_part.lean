-- Prove2me | solution 1 for GlobalTheory.T.twistedHarishChandra_isotypic_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:27:05.760632+00:00
-- url     : https://prove2.me/submissions/d13406be-fe20-4f2c-8eea-7850b6549bed

import Mathlib
import Definitions.hex_79.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraIsotypicPart
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_70.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraIsotypicPartStatement
import Theorems.hex_a8.hex_e5.Thm_GlobalTheory_Shin_HcIso_kills_hcTw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (t : F →+* F) (a b n : ℕ), n = a + b → ∀ (α A : GL (Fin a) F → ℂ) (β B : GL (Fin b) F → ℂ), IsChar ℂ ℂ A → IsChar ℂ ℂ B → Kills α A → Kills β B → Kills (hcTw t a b α β n) (hc a b A B n) := by
  first | (exact @GlobalTheory.Shin.HcIso.kills_hcTw) | (exact GlobalTheory.Shin.HcIso.kills_hcTw) | (intros; apply GlobalTheory.Shin.HcIso.kills_hcTw <;> assumption)
end _root_.GlobalTheory.T
