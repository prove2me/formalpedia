-- Prove2me | Theorems.hex_46.hex_5b.Thm_GlobalTheory_QFam_SzRing_mem_szRing_of_isIntegral
-- name    : GlobalTheory.QFam.SzRing.mem_szRing_of_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:00:00.585287+00:00
-- url     : https://prove2.me/theorems/465b9e2a-ae7e-5f55-bead-20f0edab3a84
-- title:
--   Sz Ring: mem sz Ring of is Integral
-- statement:
--   The Sz Ring construction uses the mem sz Ring of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegrallyClosedPadicIntegralSubring.lean#L42-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegrallyClosedPadicIntegralSubring.lean#L42-L69

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_6b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegrallyClosedPadicIntegralSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal (Sz)
open Polynomial
open GlobalTheory GlobalTheory.QFam GlobalTheory.QFam.SzRing
variable (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l])

theorem GlobalTheory.QFam.SzRing.mem_szRing_of_isIntegral (x : ℂ) (hx : IsIntegral (szRing l lam) x) : x ∈ szRing l lam := by sorry
