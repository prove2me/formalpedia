-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_solve_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:36:26.902386+00:00
-- url     : https://prove2.me/submissions/4eb110aa-c241-40fe-84e6-d16389b96a86

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Theorems.hex_55.hex_47.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_solve
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (N : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hAσ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A i j) ≤ C)
    (hA'σ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A' i j) ≤ C)
    (hA'σ2 : ∀ i j, T.extNorm ρ (F.radPow2 ρ) (A' i j) ≤ C)
    (hN : 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1)
    (e0 : Fin n → T.RobbaExt (F.powRadius ρ)) {E : ℝ} (hE : 0 < E)
    (he0 : ∀ i, T.extNorm (F.powRadius ρ) (topRad _) (e0 i) ≤ E) :
    ∃ (e : ℕ → Fin n → T.RobbaExt (F.powRadius ρ)) (z : ℕ → Fin n → T.RobbaExt ρ), e 0 = e0 ∧
      (∀ j, e (j + 1) = e j - (F.twistFrob A N ρ (F.powRadius_le_self ρ) (z j) -
        fun i => T.res (F.powRadius_le_self ρ) (z j i))) ∧
      (∀ j i, T.extNorm (F.powRadius ρ) (topRad _) (e j i) ≤ E / 2 ^ j) ∧
      (∀ j i, T.extNorm ρ (F.radPow ρ) (z j i) ≤ E / 2 ^ j) ∧
      (∀ j i, T.extNorm ρ (topRad ρ) (z j i) ^ p ^ F.a ≤ C * (E / 2 ^ j)) := by
  have step : ∀ (e : Fin n → T.RobbaExt (F.powRadius ρ)) (Y : ℝ), ∃ z : Fin n → T.RobbaExt ρ,
      0 < Y → (∀ i, T.extNorm (F.powRadius ρ) (topRad _) (e i) ≤ Y) →
      (∀ i, T.extNorm (F.powRadius ρ) (topRad _) (e i - (F.twistFrob A N ρ (F.powRadius_le_self ρ)
        z i - T.res (F.powRadius_le_self ρ) (z i))) ≤ Y / 2) ∧
      (∀ i, T.extNorm ρ (F.radPow ρ) (z i) ≤ Y) ∧
      (∀ i, T.extNorm ρ (topRad ρ) (z i) ^ p ^ F.a ≤ C * Y) := by
    intro e Y
    by_cases h : 0 < Y ∧ ∀ i, T.extNorm (F.powRadius ρ) (topRad _) (e i) ≤ Y
    · obtain ⟨z, hz⟩ := exists_solve ha A A' hAA N hC hAσ hA'σ hA'σ2 hN e h.1 h.2
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose g hg using step
  let D : (Fin n → T.RobbaExt ρ) → Fin n → T.RobbaExt (F.powRadius ρ) := fun z =>
    F.twistFrob A N ρ (F.powRadius_le_self ρ) z - fun i => T.res (F.powRadius_le_self ρ) (z i)
  let e : ℕ → Fin n → T.RobbaExt (F.powRadius ρ) := fun j =>
    Nat.rec e0 (fun j ej => ej - D (g ej (E / 2 ^ j))) j
  have he : ∀ j i, T.extNorm (F.powRadius ρ) (topRad _) (e j i) ≤ E / 2 ^ j := by
    intro j
    induction j with
    | zero =>
      intro i
      show T.extNorm _ _ (e0 i) ≤ E / 2 ^ 0
      simpa using he0 i
    | succ j ih =>
      intro i
      have := (hg (e j) (E / 2 ^ j) (by positivity) ih).1 i
      rw [pow_succ, ← div_div]
      exact this
  refine ⟨e, fun j => g (e j) (E / 2 ^ j), rfl, fun j => rfl, he, fun j i => ?_, fun j i => ?_⟩
  · exact (hg (e j) (E / 2 ^ j) (by positivity) (he j)).2.1 i
  · exact (hg (e j) (E / 2 ^ j) (by positivity) (he j)).2.2 i
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
