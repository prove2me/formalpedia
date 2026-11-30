-- Prove2me | Theorems.hex_03.hex_42.Thm_GlobalTheory_BK_FrobDecay_bd_sum
-- name    : GlobalTheory.BK.FrobDecay.bd_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:22.8458+00:00
-- url     : https://prove2.me/theorems/0342b5dc-174a-4fec-9ae5-14d4530614e5
-- title:
--   Frob Decay: bd sum
-- statement:
--   The Frob Decay construction uses the bd sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L24-L26

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.FrobDecay
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.BK.FrobDecay.bd_sum {α : Type} (s : Finset α) (f : α → K⟦X⟧) {ρ b : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, CoeffBd ρ b (f i)) : CoeffBd ρ b (∑ i ∈ s, f i) := by sorry
