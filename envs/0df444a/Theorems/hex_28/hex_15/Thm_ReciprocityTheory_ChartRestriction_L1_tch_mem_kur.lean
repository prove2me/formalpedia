-- Prove2me | Theorems.hex_28.hex_15.Thm_ReciprocityTheory_ChartRestriction_L1_tch_mem_kur
-- name    : ReciprocityTheory.ChartRestriction.L1.tch_mem_kur
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T21:32:55.041297+00:00
-- url     : https://prove2.me/theorems/28158e7f-3db2-438f-b96a-51e04c58397b
-- title:
--   L1: tch mem kur
-- statement:
--   The L1 construction uses the tch mem kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/ExistsTeichmullerRepModPrime.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/ExistsTeichmullerRepModPrime.lean#L21-L24

import Mathlib
import Definitions.hex_f8.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ExistsPowerMulUnitNorm
import Definitions.hex_7d.hex_9e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ExistsTeichmullerRepModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM
variable (l : ℕ) [Fact l.Prime]

theorem ReciprocityTheory.ChartRestriction.L1.tch_mem_kur {ξ : ℂ_[l]} (hξ : ξ ∈ Tch l) : ξ ∈ MaximalUnramifiedExtension l := by sorry
