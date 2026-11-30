-- Prove2me | Theorems.hex_23.hex_53.Thm_LateralTheory_E_TorSecPf_lcOf_spec
-- name    : LateralTheory.E.TorSecPf.lcOf_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:29.184375+00:00
-- url     : https://prove2.me/theorems/2353d3ce-d30b-500e-b420-5d6d11a0f4d6
-- title:
--   Tor Sec Pf: lc Of spec
-- statement:
--   The Tor Sec Pf construction uses the lc Of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L89-L90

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
variable {q : ℕ} [NeZero q] {R : Type} [CommRing R] {δ : ZMod q → R}

theorem LateralTheory.E.TorSecPf.lcOf_spec (hδ : CompleteOrthogonalIdempotents δ) (p : PrimeSpectrum R) : δ (lcOf hδ p) ∉ p.asIdeal := by sorry
