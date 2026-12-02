-- Prove2me | Theorems.hex_11.hex_59.Thm_LateralTheory_EtaleFoundations_TwTorsPf_exU_self
-- name    : LateralTheory.EtaleFoundations.TwTorsPf.exU_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:12.133475+00:00
-- url     : https://prove2.me/theorems/11593b32-4d03-54f9-8490-9f25051cd2a5
-- title:
--   Tw Tors Pf: ex U self
-- statement:
--   The Tw Tors Pf construction uses the ex U self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L55-L59

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_c2.hex_0c.Def_Development_EtaleCohomology_TateTwists_TwTorsPfR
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
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwTorsPf
variable {q : ℕ} [NeZero q] {k : Type} [Field k]

theorem LateralTheory.EtaleFoundations.TwTorsPf.exU_self (ζ0 : Prim q k) : exU ζ0 ζ0 = 1 := by sorry
