-- Prove2me | Theorems.hex_22.hex_13.Thm_LateralTheory_E_ProjFPf_rR_alg
-- name    : LateralTheory.E.ProjFPf.rR_alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:24:21.832997+00:00
-- url     : https://prove2.me/theorems/2213f008-86d3-564c-aa31-09341a5683e5
-- title:
--   Proj FPf: r R alg
-- statement:
--   The Proj FPf construction uses the r R alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjFPf.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjFPf.lean#L62-L63

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d4.hex_99.Def_Development_EtaleCohomology_EtaleSheaves_ProjFPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
open LateralTheory LateralTheory.E LateralTheory.E.ProjFPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] (f g : S)

theorem LateralTheory.E.ProjFPf.rR_alg (a : S) : rR f g (algebraMap S (Localization.Away g) a) = algebraMap S (Localization.Away (f * g)) a := by sorry
