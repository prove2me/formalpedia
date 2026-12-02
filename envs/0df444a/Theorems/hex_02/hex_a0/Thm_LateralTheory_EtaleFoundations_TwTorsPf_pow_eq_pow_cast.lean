-- Prove2me | Theorems.hex_02.hex_a0.Thm_LateralTheory_EtaleFoundations_TwTorsPf_pow_eq_pow_cast
-- name    : LateralTheory.EtaleFoundations.TwTorsPf.pow_eq_pow_cast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:15.007161+00:00
-- url     : https://prove2.me/theorems/02a0d4c3-1563-5c2c-9d69-5e0e96655267
-- title:
--   Tw Tors Pf: pow eq pow cast
-- statement:
--   The Tw Tors Pf construction uses the pow eq pow cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L17-L24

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

theorem LateralTheory.EtaleFoundations.TwTorsPf.pow_eq_pow_cast {ζ : k} (h : IsPrimitiveRoot ζ q) {m n : ℕ} (e : ζ ^ m = ζ ^ n) :
    (m : ZMod q) = (n : ZMod q) := by sorry
