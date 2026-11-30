-- Prove2me | Theorems.hex_19.hex_95.Thm_LateralTheory_E_TorSecPf_uniformF
-- name    : LateralTheory.E.TorSecPf.uniformF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:28.094433+00:00
-- url     : https://prove2.me/theorems/19952a61-6d75-56f0-a8f3-2be614a17aba
-- title:
--   Tor Sec Pf: uniform F
-- statement:
--   The Tor Sec Pf construction uses the uniform F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L245-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L245-L256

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

theorem LateralTheory.E.TorSecPf.uniformF : ∃ (N : ℕ) (t : ZMod q → Tor f g hε),
    ∀ k, (t k : Amb f g q).1 = Pi.single k (algebraMap S (Localization.Away f) f ^ N) := by sorry
