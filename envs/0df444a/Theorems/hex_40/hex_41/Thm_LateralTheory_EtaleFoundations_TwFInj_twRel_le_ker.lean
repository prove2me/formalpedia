-- Prove2me | Theorems.hex_40.hex_41.Thm_LateralTheory_EtaleFoundations_TwFInj_twRel_le_ker
-- name    : LateralTheory.EtaleFoundations.TwFInj.twRel_le_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:43.992703+00:00
-- url     : https://prove2.me/theorems/40412f21-3dad-5eb8-ba86-5cf381ee8b98
-- title:
--   Tw FInj: tw Rel le ker
-- statement:
--   The Tw FInj construction uses the tw Rel le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwFGenInjPf.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwFGenInjPf.lean#L50-L55

import Definitions.hex_4f.hex_eb.Def_Development_EtaleCohomology_TateTwists_GenConnPf
import Definitions.hex_9c.hex_8e.Def_Development_EtaleCohomology_TateTwists_TwFGenInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwFInj
variable {q : ℕ} [NeZero q] {B : Type} [CommRing B] {k : Type} [Field k] (π : B →+* k) {z : k}
  (hz : IsPrimitiveRoot z q)

theorem LateralTheory.EtaleFoundations.TwFInj.twRel_le_ker (i : ℤ) : twRel q i B ≤ LinearMap.ker (L π hz i) := by sorry
