-- Prove2me | solution 1 for GlobalTheory.ChernLevineNirenberg.cln_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:04:28.562747+00:00
-- url     : https://prove2.me/submissions/c01ec9b6-7f05-4c94-8fc2-092dd714dc65

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
import Theorems.hex_d3.hex_1b.Thm_GlobalTheory_ChernLevineNirenberg_bound_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory
open GlobalTheory.ChernLevineNirenberg
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernLevineNirenberg
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (Om : LocPot X) (w : X → ℝ) (v : Fin e → X → ℝ),
    IsPotential A Om → IsPsh A Om → A.Smooth w → (∀ x, w x ≤ 0) →
    IsPsh A (Om + LocPot.ofFun w) →
    (∀ i, A.Smooth (v i) ∧ (∀ x, -1 ≤ v i x ∧ v i x ≤ 0) ∧ IsPsh A (Om + LocPot.ofFun (v i))) →
    mInt A (fun i => Om + LocPot.ofFun (v i)) (fun x => -w x) ≤
      mInt A (fun _ => Om) (fun x => -w x) + e * mInt A (fun _ => Om) (fun _ => 1) := by
  intro e X _ _ _ A Om w v hOm hOmP hw _ hwP hv
  cases e with
  | zero =>
    have : (fun i : Fin 0 => Om + LocPot.ofFun (v i)) = fun _ => Om := funext fun i => i.elim0
    rw [this]; simp
  | succ n =>
    have h := (bound_succ A Om w v hOm hOmP hw hwP hv Finset.univ).1
    have hu : mixedFactors Om v Finset.univ = fun i => Om + LocPot.ofFun (v i) := by
      funext i; simp [mixedFactors]
    rw [hu, Finset.card_univ, Fintype.card_fin] at h
    exact h
end GlobalTheory.ChernLevineNirenberg
