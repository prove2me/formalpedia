-- Prove2me | Theorems.hex_38.hex_10.Thm_GlobalTheory_PsCo_Pc3_stExpDeriv
-- name    : GlobalTheory.PsCo.Pc3.stExpDeriv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:40:59.150885+00:00
-- url     : https://prove2.me/theorems/38104243-cef6-54c0-ae48-2d529812d36e
-- title:
--   Pc3: st Exp Deriv
-- statement:
--   The Pc3 construction uses the st Exp Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StExpDeriv.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StExpDeriv.lean#L25-L41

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

theorem GlobalTheory.PsCo.Pc3.stExpDeriv : StExpDeriv := by sorry
