-- Prove2me | Theorems.hex_20.hex_eb.Thm_P2M_LateralTheory_EtaleFoundations_PrimPf_map__C_prod_ea8cb2ea4f58
-- name    : P2M_LateralTheory_EtaleFoundations_PrimPf_map__C_prod_ea8cb2ea4f58
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:45:24.567183+00:00
-- url     : https://prove2.me/theorems/20ebd168-0297-5345-9c23-2dbc2e09337d
-- title:
--   P2 M Lateral Theory Etale Foundations Prim Pf map  C prod ea8cb2ea4f58: P2 M Lateral Theory Etale Foundations Prim Pf map  C prod ea8cb2ea4f58
-- statement:
--   The P2 M Lateral Theory Etale Foundations Prim Pf map  C prod ea8cb2ea4f58 construction uses the P2 M Lateral Theory Etale Foundations Prim Pf map  C prod ea8cb2ea4f58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L87-L89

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

theorem P2M_LateralTheory_EtaleFoundations_PrimPf_map__C_prod_ea8cb2ea4f58 (q : ℕ) [NeZero q] (s : Finset ℕ) :
    (∏ a ∈ s, (X - C (θ q ^ a))).map (φ q) = ∏ a ∈ s, (X - C (μ q ^ a)) := by sorry

alias «LateralTheory».«EtaleFoundations».«PrimPf».«mapφ_C_prod» := P2M_LateralTheory_EtaleFoundations_PrimPf_map__C_prod_ea8cb2ea4f58
