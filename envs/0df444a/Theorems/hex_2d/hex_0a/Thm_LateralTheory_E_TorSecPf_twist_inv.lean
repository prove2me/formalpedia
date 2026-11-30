-- Prove2me | Theorems.hex_2d.hex_0a.Thm_LateralTheory_E_TorSecPf_twist_inv
-- name    : LateralTheory.E.TorSecPf.twist_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:29.07581+00:00
-- url     : https://prove2.me/theorems/2d0aa316-062e-54c4-a209-57264ea46462
-- title:
--   Tor Sec Pf: twist inv
-- statement:
--   The Tor Sec Pf construction uses the twist inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L114-L117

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
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] {ε : ZMod q → A}

theorem LateralTheory.E.TorSecPf.twist_inv (hε : CompleteOrthogonalIdempotents ε) (z : ZMod q → A) (j : ZMod q) :
    ∑ c, ε c * (∑ d, ε d * z (j + c - d)) = z j := by sorry
