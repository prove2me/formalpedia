-- Prove2me | Theorems.hex_15.hex_64.Thm_P2M_GlobalTheory_VertUnitsNoeth_isIntegrallyClosed_of_absIntClosed__8e3fd2fba47f
-- name    : P2M_GlobalTheory_VertUnitsNoeth_isIntegrallyClosed_of_absIntClosed__8e3fd2fba47f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:45:49.379309+00:00
-- url     : https://prove2.me/theorems/15648528-e825-5aa7-831e-2ad5f5e8ac09
-- title:
--   P2 M Global Theory Vert Units Noeth is Integrally Closed of abs Int Closed  8e3fd2fba47f: P2 M Global Theory Vert Units Noeth is Integrally Closed of abs Int Closed  8e3fd2fba47f
-- statement:
--   The P2 M Global Theory Vert Units Noeth is Integrally Closed of abs Int Closed  8e3fd2fba47f construction uses the P2 M Global Theory Vert Units Noeth is Integrally Closed of abs Int Closed  8e3fd2fba47f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelOfDivisorOfConstants.lean#L152-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelOfDivisorOfConstants.lean#L152-L183

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_80.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelOfDivisorOfConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnitsNoeth
open GlobalTheory.NormalApprox

theorem P2M_GlobalTheory_VertUnitsNoeth_isIntegrallyClosed_of_absIntClosed__8e3fd2fba47f (T : Type) [CommRing T] [IsDomain T]
    (hT : GlobalTheory.LocAcyc.AbsIntClosed T) : IsIntegrallyClosed T := by sorry

alias «GlobalTheory».«VertUnitsNoeth».«isIntegrallyClosed_of_absIntClosed'» := P2M_GlobalTheory_VertUnitsNoeth_isIntegrallyClosed_of_absIntClosed__8e3fd2fba47f
