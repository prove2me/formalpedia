-- Prove2me | Theorems.hex_48.hex_4c.Thm_GlobalTheory_CompanionTheory_ThetaBox_exists_schwartz_box
-- name    : GlobalTheory.CompanionTheory.ThetaBox.exists_schwartz_box
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:24:53.506324+00:00
-- url     : https://prove2.me/theorems/484ca593-c415-5569-91a4-94b1bb1f9236
-- title:
--   Theta Box: exists schwartz box
-- statement:
--   The Theta Box construction uses the exists schwartz box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RemovableLogGrowthSingularity.lean#L64-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RemovableLogGrowthSingularity.lean#L64-L77

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_64.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct ContDiff Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBox
variable {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem GlobalTheory.CompanionTheory.ThetaBox.exists_schwartz_box {κ κ' : Type} [Fintype κ] [Fintype κ'] (f : SchwartzMap (κ → A) ℂ)
    (g : SchwartzMap (κ' → A) ℂ) :
    ∃ h : SchwartzMap (κ ⊕ κ' → A) ℂ, ∀ x, h x = f (x ∘ Sum.inl) * g (x ∘ Sum.inr) := by sorry
