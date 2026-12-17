-- Prove2me | Theorems.hex_3d.hex_1c.Thm_GlobalTheory_KeyOriginCut_keyOrigin
-- name    : GlobalTheory.KeyOriginCut.keyOrigin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:46:12.890185+00:00
-- url     : https://prove2.me/theorems/3d1c4a37-403f-5b1d-b5f5-a5ca54c7b145
-- title:
--   Key Origin Cut: key Origin
-- statement:
--   The Key Origin Cut construction uses the key Origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialStrictHenselisationOrigin.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialStrictHenselisationOrigin.lean#L12-L25

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictHenselisationPrimeEqStatement
import Definitions.hex_e7.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelTorsorOriginStatement
import Definitions.hex_0d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorPointOverStrictHenselisationNoetherianNormStatement
import Definitions.hex_7a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialStrictHenselisationOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginCut

theorem GlobalTheory.KeyOriginCut.keyOrigin : GlobalTheory.LocAcyc.KeyOrigin := by sorry
