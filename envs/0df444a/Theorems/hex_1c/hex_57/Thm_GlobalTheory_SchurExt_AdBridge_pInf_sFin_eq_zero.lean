-- Prove2me | Theorems.hex_1c.hex_57.Thm_GlobalTheory_SchurExt_AdBridge_pInf_sFin_eq_zero
-- name    : GlobalTheory.SchurExt.AdBridge.pInf_sFin_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:30:55.409708+00:00
-- url     : https://prove2.me/theorems/1c570c00-fc68-5309-b6c5-b12b77d1c86b
-- title:
--   Ad Bridge: p Inf s Fin eq zero
-- statement:
--   The Ad Bridge construction uses the p Inf s Fin eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogIdealSupportFinite.lean#L114-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogIdealSupportFinite.lean#L114-L114

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogIdealSupportFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.AdBridge
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.SchurExt.AdBridge.pInf_sFin_eq_zero (b : Af E) : pInf E (sFin E b) = 0 := by sorry
