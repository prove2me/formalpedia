-- Prove2me | Theorems.hex_39.hex_7e.Thm_GlobalTheory_PsCo_Pc3_pB_mode
-- name    : GlobalTheory.PsCo.Pc3.pB_mode
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:04:54.869618+00:00
-- url     : https://prove2.me/theorems/397e8ebe-c9db-5eb1-be13-1212664fe202
-- title:
--   Pc3: p B mode
-- statement:
--   The Pc3 construction uses the p B mode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StExpDeriv.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StExpDeriv.lean#L20-L23

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_44.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpConjEntriesHasFDerivAtZero
import Definitions.hex_53.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StExpDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3

theorem GlobalTheory.PsCo.Pc3.pB_mode {n : ℕ} (ε : Fin n → Bool) (B : Mode ε → ℂ) (x : Mode ε) :
    pB ε B x.1.1 x.1.2 = B x := by sorry
