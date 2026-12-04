-- Prove2me | solution 1 for FiniteEnergyPlane.notMem_range_reebOrbit_of_reeb_notMem_range_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:03:52.094807+00:00
-- url     : https://prove2.me/submissions/16980c88-9be5-422d-aaef-28dc7aa733d8

import Mathlib
import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_61.hex_9a.Thm_FiniteEnergyPlane_tendsto_of_tendsto_comp_of_injOn_isCompact
import Theorems.hex_82.hex_fa.Thm_FiniteEnergyPlane_eventually_eq_of_hasFDerivAt_of_injective

/-! Leaf e72ae128 `notMem_range_reebOrbit_of_reeb_notMem_range_fderiv` (child G of N 578b616d). -/

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem lot_notMem_range_reebOrbit_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (Q : ReebOrbit H) (hQ : Set.range Q.x ⊆ e '' closedBall 0 1) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) 1) (hR : reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    e z ∉ Set.range Q.x := by
  rintro ⟨t₀, ht₀⟩
  obtain ⟨hcd, hρ, -, hinj, hD⟩ := he
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ
  choose w hwK hwe using fun t : ℝ => hQ (Set.mem_range_self (t₀ + t))
  -- the preimage curve tends to `z`
  have hxc : Tendsto (fun t : ℝ => Q.x (t₀ + t)) (𝓝 0) (𝓝 (e z)) := by
    have h1 : Tendsto (fun t : ℝ => t₀ + t) (𝓝 0) (𝓝 t₀) := by
      simpa using (tendsto_const_nhds (x := t₀)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    rw [← ht₀]
    exact (Q.hasDerivAt t₀).continuousAt.tendsto.comp h1
  have hwt : Tendsto w (𝓝 0) (𝓝 z) :=
    tendsto_of_tendsto_comp_of_injOn_isCompact (isCompact_closedBall 0 1)
      hcd.continuous.continuousOn (hinj.mono hsub) hwK hz (by simpa [hwe] using hxc)
  -- the map `(t, v) ↦ Q.x (t₀ + t) - e (z + v)` and its derivative at `0`
  set R := reeb H (Q.x t₀) with hRdef
  let F : ℝ × ℂ → V 1 := fun p => Q.x (t₀ + p.1) - e (z + p.2)
  let L : ℝ × ℂ →L[ℝ] V 1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight R - (fderiv ℝ e z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hF : HasFDerivAt F L 0 := by
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => t₀ + p.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) 0 :=
      (hasFDerivAt_fst).const_add t₀
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => z + p.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) 0 :=
      (hasFDerivAt_snd).const_add z
    have h2' : HasFDerivAt e (fderiv ℝ e z) ((fun p : ℝ × ℂ => z + p.2) 0) := by
      simpa using (hcd.differentiable (by simp)).differentiableAt.hasFDerivAt (x := z)
    have h3 : HasFDerivAt (fun p : ℝ × ℂ => e (z + p.2))
        ((fderiv ℝ e z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) 0 :=
      HasFDerivAt.comp (f := fun p : ℝ × ℂ => z + p.2) (0 : ℝ × ℂ) h2' h2
    have h4 : HasFDerivAt (fun p : ℝ × ℂ => Q.x (t₀ + p.1))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight R) 0 :=
      by
        have h1'' : HasFDerivAt Q.x ((1 : ℝ →L[ℝ] ℝ).smulRight R)
            ((fun p : ℝ × ℂ => t₀ + p.1) 0) := by
          rw [show (fun p : ℝ × ℂ => t₀ + p.1) 0 = t₀ by simp]
          exact (Q.hasDerivAt t₀).hasFDerivAt
        have := HasFDerivAt.comp (f := fun p : ℝ × ℂ => t₀ + p.1) (0 : ℝ × ℂ) h1'' h1
        have hL : ((1 : ℝ →L[ℝ] ℝ).smulRight R).comp (ContinuousLinearMap.fst ℝ ℝ ℂ) =
            (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight R :=
          ContinuousLinearMap.ext fun q => by simp
        rw [← hL]
        exact this
    exact h4.sub h3
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨s, v⟩ hsv
    have hsv' : s • R = fderiv ℝ e z v := by
      have : s • R - fderiv ℝ e z v = 0 := by simpa [L] using hsv
      exact sub_eq_zero.mp this
    by_cases hs : s = 0
    · subst hs
      have : fderiv ℝ e z v = fderiv ℝ e z 0 := by simpa using hsv'.symm
      rw [hD z (hsub hz) this]
      rfl
    · exfalso
      apply hR
      refine ⟨s⁻¹ • v, ?_⟩
      rw [map_smul, ← hsv', smul_smul, inv_mul_cancel₀ hs, one_smul, hRdef, ht₀]
  -- the path `t ↦ (t, w t - z)`
  let p : ℝ → ℝ × ℂ := fun t => (t, w t - z)
  have hp : Tendsto p (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h2 : Tendsto (fun t : ℝ => w t - z) (𝓝[≠] 0) (𝓝 0) := by
      have := (hwt.sub (tendsto_const_nhds (x := z)))
      rw [sub_self] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    simpa [p, Prod.zero_eq_mk] using h1.prodMk_nhds h2
  have heq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), F (p t) = F 0 := by
    refine Eventually.of_forall fun t => ?_
    simp only [F, p, add_sub_cancel, Prod.fst_zero, Prod.snd_zero, add_zero, hwe, sub_self, ht₀]
  have hev := eventually_eq_of_hasFDerivAt_of_injective hF hLinj hp heq
  obtain ⟨t, ht, htne⟩ := (hev.and self_mem_nhdsWithin).exists
  exact htne (congrArg Prod.fst ht)

end FiniteEnergyPlane

open Metric in
theorem solution (H : FiniteEnergyPlane.V 1 → ℝ)
    (hH : FiniteEnergyPlane.IsStrictlyStarShapedLevel H) (e : ℂ → FiniteEnergyPlane.V 1) (ρ : ℝ)
    (he : FiniteEnergyPlane.IsEmbeddedDisk H e ρ) (Q : FiniteEnergyPlane.ReebOrbit H)
    (hQ : Set.range Q.x ⊆ e '' closedBall 0 1) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1)
    (hR : FiniteEnergyPlane.reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    e z ∉ Set.range Q.x :=
  FiniteEnergyPlane.lot_notMem_range_reebOrbit_aux H hH e ρ he Q hQ z hz hR
