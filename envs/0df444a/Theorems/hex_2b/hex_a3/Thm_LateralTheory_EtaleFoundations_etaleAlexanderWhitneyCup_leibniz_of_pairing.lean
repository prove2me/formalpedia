-- Prove2me | Theorems.hex_2b.hex_a3.Thm_LateralTheory_EtaleFoundations_etaleAlexanderWhitneyCup_leibniz_of_pairing
-- name    : LateralTheory.EtaleFoundations.etaleAlexanderWhitneyCup_leibniz_of_pairing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:36.095081+00:00
-- url     : https://prove2.me/theorems/2ba36a83-cb3b-578e-9d80-d3ce0ed24b3e
-- title:
--   Etale Foundations: etale Alexander Whitney Cup leibniz of pairing
-- statement:
--   The Etale Foundations construction uses the etale Alexander Whitney Cup leibniz of pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupLeibnizOfPairing.lean#L79-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupLeibnizOfPairing.lean#L79-L127

import Definitions.hex_61.hex_6e.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibniz
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW
open LateralTheory.EtaleFoundations.AWLeib

theorem LateralTheory.EtaleFoundations.etaleAlexanderWhitneyCup_leibniz_of_pairing : LateralTheory.EtaleFoundations.EtaleAlexanderWhitneyCupLeibniz := by sorry
