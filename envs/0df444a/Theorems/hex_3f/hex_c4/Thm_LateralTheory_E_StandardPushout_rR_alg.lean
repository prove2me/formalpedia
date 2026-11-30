-- Prove2me | Theorems.hex_3f.hex_c4.Thm_LateralTheory_E_StandardPushout_rR_alg
-- name    : LateralTheory.E.StandardPushout.rR_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:22.101503+00:00
-- url     : https://prove2.me/theorems/3fc43b67-9891-5ca1-bea7-afbf1d1514a9
-- title:
--   Standard Pushout: r R alg
-- statement:
--   The Standard Pushout construction uses the r R alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdPBPf.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdPBPf.lean#L26-L27

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_c4.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_StdPBPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StandardPushout
variable {S : Type} [CommRing S] (f g : S)

theorem LateralTheory.E.StandardPushout.rR_alg (s : S) : LateralTheory.E.t_E1Cut.rR f g (algebraMap S _ s) = algebraMap S _ s := by sorry
