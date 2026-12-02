-- Prove2me | Theorems.hex_02.hex_b8.Thm_GlobalTheory_T_monicPolynomialsHaveRoots_iff_integrallyClosed_algClosed
-- name    : GlobalTheory.T.monicPolynomialsHaveRoots_iff_integrallyClosed_algClosed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:26:30.693192+00:00
-- url     : https://prove2.me/theorems/02b85ccc-48ff-5d36-9047-7bcf826fe024
-- title:
--   T: monic Polynomials Have Roots iff integrally Closed alg Closed
-- statement:
--   The T construction uses the monic Polynomials Have Roots iff integrally Closed alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialsHaveRootsIffIntegrallyClosedAlgCStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialsHaveRootsIffIntegrallyClosedAlgCStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialsHaveRootsIffIntegrallyClosedAlgC
import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_3d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialsHaveRootsIffIntegrallyClosedAlgCStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.monicPolynomialsHaveRoots_iff_integrallyClosed_algClosed : ∀ (D : Type) [CommRing D] [IsDomain D], AIC D ↔ (IsIntegrallyClosed D ∧ IsAlgClosed (FractionRing D)) := by sorry
