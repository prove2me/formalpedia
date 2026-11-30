-- Prove2me | solution 1 for GlobalTheory.ChernLevineNirenberg.bound_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:20:27.449063+00:00
-- url     : https://prove2.me/submissions/6b49e9cb-4dd8-43b2-90e7-7001c73b92fc

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_ChernLevineNirenberg_step
import Theorems.hex_f0.hex_25.Thm_GlobalTheory_ChernLevineNirenberg_step_mass
import Theorems.hex_71.hex_ee.Thm_GlobalTheory_ChernLevineNirenberg_mInt_front
import Theorems.hex_c1.hex_9b.Thm_GlobalTheory_ChernLevineNirenberg_tail_update
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun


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
theorem _root_.solution {n : ℕ} [CompactSpace X] [T2Space X] (A : FinHolAtlas (n + 1) X)
    (Om : LocPot X) (w : X → ℝ) (v : Fin (n + 1) → X → ℝ) (hOm : IsPotential A Om)
    (hOmP : IsPsh A Om) (hw : A.Smooth w) (hwP : IsPsh A (Om + LocPot.ofFun w))
    (hv : ∀ i, A.Smooth (v i) ∧ (∀ x, -1 ≤ v i x ∧ v i x ≤ 0) ∧
      IsPsh A (Om + LocPot.ofFun (v i))) (S : Finset (Fin (n + 1))) :
    mInt A (mixedFactors Om v S) (fun x => -w x) ≤
        mInt A (fun _ => Om) (fun x => -w x) + S.card * mInt A (fun _ => Om) (fun _ => 1) ∧
      mInt A (mixedFactors Om v S) (fun _ => 1) = mInt A (fun _ => Om) (fun _ => 1) := by
  have hP : ∀ S i, IsPotential A (mixedFactors Om v S i) ∧ IsPsh A (mixedFactors Om v S i) := by
    intro S i
    unfold mixedFactors
    split_ifs
    · exact ⟨isPotentialAdd A Om _ hOm (isPotential_ofFun A _ (hv i).1), (hv i).2.2⟩
    · exact ⟨hOm, hOmP⟩
  induction S using Finset.induction_on with
  | empty =>
    have : mixedFactors Om v ∅ = fun _ => Om := by funext i; simp [mixedFactors]
    rw [this]; simp
  | insert k S hk ih =>
    have hkS : mixedFactors Om v S k = Om := by simp [mixedFactors, hk]
    have hupd : mixedFactors Om v (insert k S) =
        Function.update (mixedFactors Om v S) k (Om + LocPot.ofFun (v k)) := by
      funext i
      by_cases h : i = k
      · subst h; simp [mixedFactors]
      · simp [mixedFactors, h, Function.update_of_ne h]
    set τ := Fin.tail (mixedFactors Om v S ∘ Equiv.swap 0 k) with hτdef
    have hτ : ∀ j, IsPotential A (τ j) ∧ IsPsh A (τ j) := fun j => hP S _
    have eS : ∀ g, mInt A (mixedFactors Om v S) g = mInt A (Fin.cons Om τ) g := by
      intro g; rw [mInt_front A _ k g, hkS]
    have eI : ∀ g, mInt A (mixedFactors Om v (insert k S)) g =
        mInt A (Fin.cons (Om + LocPot.ofFun (v k)) τ) g := by
      intro g
      rw [mInt_front A _ k g, hupd, tail_update, Function.update_self]
    have s1 := step A Om τ w (v k) hOm hOmP (fun j => (hτ j).1) (fun j => (hτ j).2) hw hwP
      (hv k).1 (fun x => ((hv k).2.1 x).1) (fun x => ((hv k).2.1 x).2)
    have s2 := step_mass A Om τ (v k) hOm (fun j => (hτ j).1) (hv k).1
    rw [eI, eI, s2, ← eS]
    rw [← eS, ← eS] at s1
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ih2⟩
    rw [Finset.card_insert_of_notMem hk]
    push_cast
    rw [ih2] at s1
    linarith
end GlobalTheory.ChernLevineNirenberg
