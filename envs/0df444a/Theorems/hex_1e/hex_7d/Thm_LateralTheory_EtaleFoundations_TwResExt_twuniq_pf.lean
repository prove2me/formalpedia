-- Prove2me | Theorems.hex_1e.hex_7d.Thm_LateralTheory_EtaleFoundations_TwResExt_twuniq_pf
-- name    : LateralTheory.EtaleFoundations.TwResExt.twuniq_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:36:16.13771+00:00
-- url     : https://prove2.me/theorems/1e7d7694-7813-59f1-b32f-7b26e4efee07
-- title:
--   Tw Res Ext: twuniq pf
-- statement:
--   The Tw Res Ext construction uses the twuniq pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveExtensionAlongQuasiIsoFromSingle.lean#L111-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveExtensionAlongQuasiIsoFromSingle.lean#L111-L121

import Definitions.hex_76.hex_f8.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionUniversalExtension
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem LateralTheory.EtaleFoundations.TwResExt.twuniq_pf : LateralTheory.EtaleFoundations.EtaleTateTwistHomDeterminedByGenerators := by sorry
