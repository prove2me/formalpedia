-- Prove2me | Theorems.hex_0a.hex_6f.Thm_LateralTheory_EtaleFoundations_PrimPf_R_prod_geom
-- name    : LateralTheory.EtaleFoundations.PrimPf.R_prod_geom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:25:58.534891+00:00
-- url     : https://prove2.me/theorems/0a6f91ae-6977-5d59-88fc-3b5e1a0f4d3a
-- title:
--   Prim Pf: R prod geom
-- statement:
--   The Prim Pf construction uses the R prod geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L110-L115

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

theorem LateralTheory.EtaleFoundations.PrimPf.R_prod_geom (n : ℕ) [NeZero (n + 1)] :
    ∏ i ∈ range n, (X - C (θ (n + 1) ^ (i + 1))) = ∑ i ∈ range (n + 1), (X ^ i : (R (n + 1))[X]) := by sorry
