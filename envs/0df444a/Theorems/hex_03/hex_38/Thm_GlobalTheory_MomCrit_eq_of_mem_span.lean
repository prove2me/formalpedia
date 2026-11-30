-- Prove2me | Theorems.hex_03.hex_38.Thm_GlobalTheory_MomCrit_eq_of_mem_span
-- name    : GlobalTheory.MomCrit.eq_of_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:40.787889+00:00
-- url     : https://prove2.me/theorems/033816b4-64a0-4169-8fef-0e4f5d5eece9
-- title:
--   Mom Crit: eq of mem span
-- statement:
--   The Mom Crit construction uses the eq of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L189-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L189-L197

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomCrit.eq_of_mem_span (ι : ℂ ≃+* ℂ_[q]) {κ : Type} [Fintype κ] {v : κ → V} {G : V → ℂ}
    (μ : C(κ → ℤ_[q], ℂ_[q]) →L[ℂ_[q]] ℂ_[q]) (h : ∀ n, μ (evalFn ι (Bp n)) = ι (jetL v G (Bp n)))
    (P : MvPolynomial κ ℂ) (hP : P ∈ Submodule.span ℂ (Set.range (Bp (κ := κ)))) :
    μ (evalFn ι P) = ι (jetL v G P) := by sorry
