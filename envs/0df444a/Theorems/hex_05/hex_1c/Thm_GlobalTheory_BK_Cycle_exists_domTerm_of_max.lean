-- Prove2me | Theorems.hex_05.hex_1c.Thm_GlobalTheory_BK_Cycle_exists_domTerm_of_max
-- name    : GlobalTheory.BK.Cycle.exists_domTerm_of_max
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:34.71963+00:00
-- url     : https://prove2.me/theorems/051c7477-8f00-4c60-bcea-d2d5751626e6
-- title:
--   Cycle: exists dom Term of max
-- statement:
--   The Cycle construction uses the exists dom Term of max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L120-L125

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
omit [IsUltrametricDist K]

theorem GlobalTheory.BK.Cycle.exists_domTerm_of_max {ρ : ℝ} {f : K⟦X⟧} {c : ℝ} (hc : 0 < c)
    (h : ∀ n, ‖coeff n f‖ * ρ ^ n ≤ c) (h' : ∃ n, ‖coeff n f‖ * ρ ^ n = c) :
    ∃ i, DomTerm ρ f i c := by sorry
