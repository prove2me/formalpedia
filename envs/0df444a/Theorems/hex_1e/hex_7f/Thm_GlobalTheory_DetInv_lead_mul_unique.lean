-- Prove2me | Theorems.hex_1e.hex_7f.Thm_GlobalTheory_DetInv_lead_mul_unique
-- name    : GlobalTheory.DetInv.lead_mul_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:56:24.362948+00:00
-- url     : https://prove2.me/theorems/1e7f90b4-c381-511b-a8e1-6208a798fe9a
-- title:
--   Det Inv: lead mul unique
-- statement:
--   The Det Inv construction uses the lead mul unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeadMulUnique.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeadMulUnique.lean#L8-L24

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_7e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadMulUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.lead_mul_unique : ∀ (R C : Type) [CommRing R] [Field C] (f : R →+* C) (ξ r y : R) (n : ℕ) (c c' : C), ξ ∈ nonZeroDivisors R → Lead f ξ r n c → Lead f ξ (y * r) n c' → c' = f y * c := by sorry
