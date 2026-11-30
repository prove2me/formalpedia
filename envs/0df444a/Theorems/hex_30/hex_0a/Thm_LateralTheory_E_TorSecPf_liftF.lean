-- Prove2me | Theorems.hex_30.hex_0a.Thm_LateralTheory_E_TorSecPf_liftF
-- name    : LateralTheory.E.TorSecPf.liftF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:36.851438+00:00
-- url     : https://prove2.me/theorems/300a65b7-4e3d-5c4e-9a56-0a5631a189b4
-- title:
--   Tor Sec Pf: lift F
-- statement:
--   The Tor Sec Pf construction uses the lift F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L167-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L167-L191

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

theorem LateralTheory.E.TorSecPf.liftF (k : ZMod q) : ∃ (N : ℕ) (t : Tor f g hε),
    (t : Amb f g q).1 = Pi.single k (algebraMap S (Localization.Away f) f ^ N) := by sorry
