-- Prove2me | Theorems.hex_20.hex_1e.Thm_GlobalTheory_JSW_RapidModel_rspan_triv
-- name    : GlobalTheory.JSW.RapidModel.rspan_triv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:50:45.538852+00:00
-- url     : https://prove2.me/theorems/201e85d4-4cb7-5d5e-9d94-814d1dc14f52
-- title:
--   Rapid Model: rspan triv
-- statement:
--   The Rapid Model construction uses the rspan triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KerInfIntegrableOfMemRspan.lean#L167-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KerInfIntegrableOfMemRspan.lean#L167-L168

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.RapidModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.RapidModel.rspan_triv (ha : a ≤ 1) : rspan (CuspSub.triv E ha) = Submodule.span ℂ {fun _ => 1} := by sorry
