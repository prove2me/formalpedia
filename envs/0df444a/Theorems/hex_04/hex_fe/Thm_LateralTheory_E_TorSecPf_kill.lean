-- Prove2me | Theorems.hex_04.hex_fe.Thm_LateralTheory_E_TorSecPf_kill
-- name    : LateralTheory.E.TorSecPf.kill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:57:40.066532+00:00
-- url     : https://prove2.me/theorems/04feffae-5090-5c92-b911-36748373cf6d
-- title:
--   Tor Sec Pf: kill
-- statement:
--   The Tor Sec Pf construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L125-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L125-L142

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε

theorem LateralTheory.E.TorSecPf.kill (s : Tor f g hε →+* S) (hs : ∀ a, s (torMap f g hε a) = a) (t : Tor f g hε) (a : S)
    (h1 : ∀ k, ∃ n : ℕ, algebraMap S (Localization.Away f) a ^ n * (t : Amb f g q).1 k = 0)
    (h2 : ∀ k, ∃ n : ℕ, algebraMap S (Localization.Away g) a ^ n * (t : Amb f g q).2 k = 0) :
    ∃ N : ℕ, a ^ N * s t = 0 := by sorry
