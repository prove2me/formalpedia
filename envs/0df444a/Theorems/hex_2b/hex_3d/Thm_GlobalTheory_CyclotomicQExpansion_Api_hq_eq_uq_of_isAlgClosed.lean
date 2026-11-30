-- Prove2me | Theorems.hex_2b.hex_3d.Thm_GlobalTheory_CyclotomicQExpansion_Api_hq_eq_uq_of_isAlgClosed
-- name    : GlobalTheory.CyclotomicQExpansion.Api.hq_eq_uq_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:38:20.689857+00:00
-- url     : https://prove2.me/theorems/2b3df4e4-d3ea-475e-978e-e5fd55f67e47
-- title:
--   Api: hq eq uq of is Alg Closed
-- statement:
--   The Api construction uses the hq eq uq of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L219-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L219-L220

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] coeff_cm coeff_qD
omit [Algebra ℚ Ω]

theorem GlobalTheory.CyclotomicQExpansion.Api.hq_eq_uq_of_isAlgClosed [IsAlgClosed Ω] {q : ℕ} (hq0 : 0 < q) {φ : HahnSeries ℚ Ω} (hφ : IsLat 1 φ) :
    hq ε q φ = uq q φ := by sorry
