-- Prove2me | solution 1 for GlobalTheory.T.mixed_integral_bound_scaled_potentials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:00:19.201054+00:00
-- url     : https://prove2.me/submissions/63c928b2-abd0-4e30-83ca-375c24388594

import Mathlib
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentials
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Theorems.hex_0a.hex_0e.Thm_GlobalTheory_PotOsc_mInt_le_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Om : LocPot X) (w : X → ℝ) (u : Fin e → X → ℝ) (M : ℝ), 1 ≤ M → IsPotential A Om → IsPsh A Om → A.Smooth w → (∀ x, w x ≤ 0) → IsPsh A (Om + LocPot.ofFun w) → (∀ i, A.Smooth (u i) ∧ (∀ x, -M ≤ u i x ∧ u i x ≤ 0) ∧ IsPsh A (Om + LocPot.ofFun (u i))) → mInt A (fun i => Om + LocPot.ofFun (u i)) (fun x => -w x) ≤ M ^ e * (mInt A (fun _ => Om) (fun x => -w x) + e * mInt A (fun _ => Om) (fun _ => 1)) := by
  first | exact @GlobalTheory.PotOsc.mInt_le_pow_mul | exact GlobalTheory.PotOsc.mInt_le_pow_mul | (intros; apply GlobalTheory.PotOsc.mInt_le_pow_mul <;> assumption)
end _root_.GlobalTheory.T
