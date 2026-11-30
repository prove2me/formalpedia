-- Prove2me | Theorems.hex_1b.hex_f4.Thm_LateralTheory_Fin_EtaleMayerVietorisChainsShortExact_etale_mayer_vietoris_short_exact_sequence_free_of_components
-- name    : LateralTheory.Fin.EtaleMayerVietorisChainsShortExact.etale_mayer_vietoris_short_exact_sequence_free_of_components
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:55:01.70532+00:00
-- url     : https://prove2.me/theorems/1bf47a6c-97a1-5033-b1ea-79d5624c8ae0
-- title:
--   Etale Mayer Vietoris Chains Short Exact: etale mayer vietoris short exact sequence free of components
-- statement:
--   The Etale Mayer Vietoris Chains Short Exact construction uses the etale mayer vietoris short exact sequence free of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleMayerVietorisShortExactSequenceFreeOfCompon.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleMayerVietorisShortExactSequenceFreeOfCompon.lean#L5-L6

import Definitions.hex_26.hex_52.Def_Development_EtaleCohomology_TateTwists_EtaleFreePresheafMayerVietorisShortExactHolds
import Definitions.hex_5a.hex_6a.Def_Development_EtaleCohomology_TateTwists_EtaleChainsMayerVietorisShortExactOfFree
import Definitions.hex_cd.hex_6f.Def_Development_EtaleCohomology_TateTwists_EtaleMayerVietorisShortExactSequenceFreeOfCompon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleMayerVietorisChainsShortExact

theorem LateralTheory.Fin.EtaleMayerVietorisChainsShortExact.etale_mayer_vietoris_short_exact_sequence_free_of_components : LateralTheory.EtaleFoundations.EtaleFreePresheafMayerVietorisShortExact := by sorry
