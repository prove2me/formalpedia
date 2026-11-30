-- Prove2me | Theorems.hex_3d.hex_8f.Thm_LateralTheory_EtaleFoundations_PrimPf_root_of_prim
-- name    : LateralTheory.EtaleFoundations.PrimPf.root_of_prim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:21.210787+00:00
-- url     : https://prove2.me/theorems/3d8f63ba-d393-4c47-9bb4-937ba3635608
-- title:
--   Prim Pf: root of prim
-- statement:
--   The Prim Pf construction uses the root of prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L48-L50

import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_e4.hex_5e.Def_Development_EtaleCohomology_TateTwists_CyclotomicPrimitiveRootProductIdentitiesOfAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimPf

theorem LateralTheory.EtaleFoundations.PrimPf.root_of_prim {q r a : ℕ} [NeZero q] (hr : 0 < r) (h : IsPrimitiveRoot (μ q ^ a) r) :
    aeval (θ q ^ a) (cyclotomic r ℤ) = 0 := by sorry
