-- Prove2me | Theorems.hex_42.hex_de.Thm_GlobalTheory_BK_Cycle_norm_sum_mul_lt
-- name    : GlobalTheory.BK.Cycle.norm_sum_mul_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:45.391803+00:00
-- url     : https://prove2.me/theorems/42de2cb1-1529-4a88-a3f4-fb59bd19a725
-- title:
--   Cycle: norm sum mul lt
-- statement:
--   The Cycle construction uses the norm sum mul lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L30-L35

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.BK.Cycle.norm_sum_mul_lt {ι : Type} (s : Finset ι) (F : ι → K) {w c : ℝ} (hw : 0 ≤ w) (hc : 0 < c)
    (h : ∀ p ∈ s, ‖F p‖ * w < c) : ‖∑ p ∈ s, F p‖ * w < c := by sorry
