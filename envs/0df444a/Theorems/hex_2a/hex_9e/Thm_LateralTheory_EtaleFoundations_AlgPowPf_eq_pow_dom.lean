-- Prove2me | Theorems.hex_2a.hex_9e.Thm_LateralTheory_EtaleFoundations_AlgPowPf_eq_pow_dom
-- name    : LateralTheory.EtaleFoundations.AlgPowPf.eq_pow_dom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:43:43.465155+00:00
-- url     : https://prove2.me/theorems/2a9ec66f-6f36-5a20-8c99-846f86cb8852
-- title:
--   Alg Pow Pf: eq pow dom
-- statement:
--   The Alg Pow Pf construction uses the eq pow dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/AlgPowPfR.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/AlgPowPfR.lean#L16-L21

import Definitions.hex_7d.hex_30.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfZarR
import Definitions.hex_b3.hex_c0.Def_Development_EtaleCohomology_TateTwists_AlgPowPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AlgPowPf

theorem LateralTheory.EtaleFoundations.AlgPowPf.eq_pow_dom {K : Type} [CommRing K] [IsDomain K] (q : ℕ) [NeZero q] (z x : K)
    (hz : IsPrimitiveRoot z q) (hx : IsPrimitiveRoot x q) : ∃ b : (ZMod q)ˣ, x = z ^ (b : ZMod q).val := by sorry
