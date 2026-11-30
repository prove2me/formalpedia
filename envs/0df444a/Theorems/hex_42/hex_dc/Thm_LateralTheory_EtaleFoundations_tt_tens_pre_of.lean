-- Prove2me | Theorems.hex_42.hex_dc.Thm_LateralTheory_EtaleFoundations_tt_tens_pre_of
-- name    : LateralTheory.EtaleFoundations.tt_tens_pre_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:41:57.30892+00:00
-- url     : https://prove2.me/theorems/42dc15dc-0fd5-581d-9089-aa1a6b34395c
-- title:
--   Etale Foundations: tt tens pre of
-- statement:
--   The Etale Foundations construction uses the tt tens pre of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensPrePf.lean#L120-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensPrePf.lean#L120-L120

import Definitions.hex_f2.hex_53.Def_Development_EtaleCohomology_TateTwists_TtTensExPf
import Definitions.hex_f2.hex_f7.Def_Development_EtaleCohomology_TateTwists_TtTensPrePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.tt_tens_pre_of : tt_tens_pre := by sorry
