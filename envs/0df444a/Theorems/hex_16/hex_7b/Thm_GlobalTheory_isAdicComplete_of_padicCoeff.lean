-- Prove2me | Theorems.hex_16.hex_7b.Thm_GlobalTheory_isAdicComplete_of_padicCoeff
-- name    : GlobalTheory.isAdicComplete_of_padicCoeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:33:23.509808+00:00
-- url     : https://prove2.me/theorems/167b4680-8c7a-5d99-aa3b-07c4b75b2f5b
-- title:
--   Global Theory: is Adic Complete of padic Coeff
-- statement:
--   The Global Theory construction uses the is Adic Complete of padic Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteOfPadicCoeff.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteOfPadicCoeff.lean#L29-L35

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_90.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfPadicCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.T2
open GlobalTheory

theorem GlobalTheory.isAdicComplete_of_padicCoeff {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] (h : PadicCoeff p O) : IsAdicComplete (IsLocalRing.maximalIdeal O) O := by sorry
