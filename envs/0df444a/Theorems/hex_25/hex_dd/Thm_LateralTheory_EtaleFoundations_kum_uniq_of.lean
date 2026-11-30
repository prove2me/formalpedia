-- Prove2me | Theorems.hex_25.hex_dd.Thm_LateralTheory_EtaleFoundations_kum_uniq_of
-- name    : LateralTheory.EtaleFoundations.kum_uniq_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:57:34.944895+00:00
-- url     : https://prove2.me/theorems/25dd2c96-ff0d-5d5f-9a33-ecd08ea56e5c
-- title:
--   Etale Foundations: kum uniq of
-- statement:
--   The Etale Foundations construction uses the kum uniq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumUniqPf.lean#L34-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumUniqPf.lean#L34-L57

import Definitions.hex_b1.hex_4f.Def_Development_EtaleCohomology_TateTwists_KumAddPf
import Definitions.hex_9b.hex_a7.Def_Development_EtaleCohomology_TateTwists_KumUniqPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.kum_uniq_of (hl : uniq_prim_loc) (hg : sections_unique_of_local_agreement) (hb : uniq_ev_basic) : kum_uniq := by sorry
