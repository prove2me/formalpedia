-- Prove2me | Theorems.hex_3b.hex_f3.Thm_LateralTheory_EtaleFoundations_AlgPowPf_root_dom
-- name    : LateralTheory.EtaleFoundations.AlgPowPf.root_dom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:43:14.44379+00:00
-- url     : https://prove2.me/theorems/3bf367d6-4b7c-5b12-a8d2-75fe28c7a8b5
-- title:
--   Alg Pow Pf: root dom
-- statement:
--   The Alg Pow Pf construction uses the root dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/AlgPowPfR.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/AlgPowPfR.lean#L8-L14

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

theorem LateralTheory.EtaleFoundations.AlgPowPf.root_dom {K : Type} [CommRing K] [IsDomain K] (q : ℕ) [NeZero q] (hq : (q : K) ≠ 0) (z : K)
    (hz : aeval z (cyclotomic q ℤ) = 0) : IsPrimitiveRoot z q := by sorry
