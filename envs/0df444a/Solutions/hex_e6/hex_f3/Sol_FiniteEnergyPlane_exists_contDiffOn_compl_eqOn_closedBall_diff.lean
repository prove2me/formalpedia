-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffOn_compl_eqOn_closedBall_diff
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T06:41:34.414482+00:00
-- url     : https://prove2.me/submissions/9177dac2-88fc-41df-8a3a-94faddc335b0

import Mathlib
import Theorems.hex_5a.hex_02.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_eqOn_closedBall



namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Manifold

theorem exists_contDiffOn_compl_eqOn_closedBall_diff_aux {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (Γ : Finset ℂ) (hΓ : (Γ : Set ℂ) ⊆ ball 0 1)
    (f : ℂ → F) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1 \ (Γ : Set ℂ))) :
    ∃ g : ℂ → F, ContDiffOn ℝ ∞ g (Γ : Set ℂ)ᶜ ∧ EqOn g f (closedBall 0 1 \ (Γ : Set ℂ)) := by
  have hΓc : IsCompact (Γ : Set ℂ) := Γ.finite_toSet.isCompact
  obtain ⟨δ, hδ, hδs⟩ := hΓc.exists_cthickening_subset_open isOpen_ball hΓ
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ)
    hΓc.isClosed (t := cthickening δ (Γ : Set ℂ))
    ((self_subset_thickening hδ _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening))
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hΓo : IsOpen (Γ : Set ℂ)ᶜ := hΓc.isClosed.isOpen_compl
  -- the part away from the punctures
  have h1 : ContDiffOn ℝ ∞ (fun z => (1 - χ z) • f z) (closedBall 0 1) := by
    intro z hz
    by_cases hzΓ : z ∈ (Γ : Set ℂ)
    · have hev : (fun z => (1 - χ z) • f z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(mem_nhdsSet_iff_forall.1 hχ1) z hzΓ] with y hy
        have hy' : χ y = 1 := hy
        show (1 - χ y) • f y = 0
        rw [hy', sub_self, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have h := hf z ⟨hz, hzΓ⟩
      have h' : ContDiffWithinAt ℝ ∞ f (closedBall 0 1) z :=
        h.mono_of_mem_nhdsWithin (by
          rw [diff_eq]; exact inter_mem_nhdsWithin _ (hΓo.mem_nhds hzΓ))
      exact (contDiffAt_const.sub hχ.contDiffAt).contDiffWithinAt.smul h'
  obtain ⟨g, hg, -, hge⟩ := exists_contDiff_hasCompactSupport_eqOn_closedBall _ h1
  refine ⟨fun z => g z + χ z • f z, ?_, ?_⟩
  · intro z hz
    refine ContDiffAt.contDiffWithinAt (hg.contDiffAt.add ?_)
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · have hn : closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) ∈ 𝓝 z :=
        inter_mem (mem_of_superset (isOpen_ball.mem_nhds hzb) ball_subset_closedBall)
          (hΓo.mem_nhds hz)
      exact hχ.contDiffAt.smul (hf.contDiffAt hn)
    · have hn : (cthickening δ (Γ : Set ℂ))ᶜ ∈ 𝓝 z :=
        isClosed_cthickening.isOpen_compl.mem_nhds fun h => hzb (hδs h)
      refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hn] with y hy
      simp [hχ0 y hy]
  · intro z hz
    have := hge hz.1
    simp only at this ⊢
    rw [this, ← add_smul]; simp

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set
open scoped ContDiff

theorem solution {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (Γ : Finset ℂ) (hΓ : (Γ : Set ℂ) ⊆ ball 0 1)
    (f : ℂ → F) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1 \ (Γ : Set ℂ))) :
    ∃ g : ℂ → F, ContDiffOn ℝ ∞ g (Γ : Set ℂ)ᶜ ∧ EqOn g f (closedBall 0 1 \ (Γ : Set ℂ)) :=
  exists_contDiffOn_compl_eqOn_closedBall_diff_aux Γ hΓ f hf
