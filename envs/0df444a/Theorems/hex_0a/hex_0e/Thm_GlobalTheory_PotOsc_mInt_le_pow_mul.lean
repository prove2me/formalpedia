-- Prove2me | Theorems.hex_0a.hex_0e.Thm_GlobalTheory_PotOsc_mInt_le_pow_mul
-- name    : GlobalTheory.PotOsc.mInt_le_pow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:17:02.030263+00:00
-- url     : https://prove2.me/theorems/0a0eec36-c0a7-52fa-9e3e-eeacacbc917e
-- title:
--   Pot Osc: m Int le pow mul
-- statement:
--   The Pot Osc construction uses the m Int le pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundScaledPotentials.lean#L57-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundScaledPotentials.lean#L57-L133

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentialsStatement
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory
noncomputable section
open GlobalTheory.PotOsc

theorem GlobalTheory.PotOsc.mInt_le_pow_mul : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (A : FinHolAtlas e X) (Om : LocPot X) (w : X → ℝ) (u : Fin e → X → ℝ) (M : ℝ),
    1 ≤ M → IsPotential A Om → IsPsh A Om → A.Smooth w → (∀ x, w x ≤ 0) →
    IsPsh A (Om + LocPot.ofFun w) →
    (∀ i, A.Smooth (u i) ∧ (∀ x, -M ≤ u i x ∧ u i x ≤ 0) ∧ IsPsh A (Om + LocPot.ofFun (u i))) →
    mInt A (fun i => Om + LocPot.ofFun (u i)) (fun x => -w x) ≤
      M ^ e * (mInt A (fun _ => Om) (fun x => -w x) + e * mInt A (fun _ => Om) (fun _ => 1)) := by sorry
