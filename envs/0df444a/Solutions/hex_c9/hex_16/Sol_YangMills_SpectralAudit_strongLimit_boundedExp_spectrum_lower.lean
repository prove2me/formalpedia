-- Prove2me | solution 1 for YangMills.SpectralAudit.strongLimit_boundedExp_spectrum_lower
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:55:51.154313+00:00
-- url     : https://prove2.me/submissions/e7d4a9f9-9291-4140-b420-418c91c1177e

import Definitions.hex_2a.hex_fc.Def_BoundedExp_Defs
import Theorems.hex_2e.hex_3e.Thm_YangMills_SpectralAudit_strongLimit_vacuum_bound
import Theorems.hex_72.hex_a4.Thm_YangMills_SpectralAudit_boundedExp_norm_le_iff_spectrum_lower

open YangMills.SpectralAudit

open Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem solution [CompleteSpace H]
    {ι : Type*} {l : Filter ι} [NeBot l]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {τ m : ℝ} (hτ : 0 < τ)
    (S : ι → H →L[ℂ] H)
    (hScontract : ∀ j x, ‖S j x‖ ≤ ‖x‖)
    (hS : ∀ x, Tendsto (fun j => S j x) l (𝓝 (boundedExp A τ x)))
    (hgap : ∀ j x, ‖S j x‖ ≤ Real.exp (-τ * m) * ‖x‖) :
    ∀ x ∈ spectrum ℝ A, m ≤ x := by
  apply (boundedExp_norm_le_iff_spectrum_lower A hA hτ).mp
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _)
  intro x
  have hQ : ∀ y : H, Tendsto
      (fun _ : ι => (1 : H →L[ℂ] H) y) l (𝓝 ((1 : H →L[ℂ] H) y)) := by
    intro y
    simpa only [one_apply_eq_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => y) l (𝓝 y))
  have hgap' : ∀ j y, ‖S j ((1 : H →L[ℂ] H) y)‖ ≤
      Real.exp (-τ * m) * ‖(1 : H →L[ℂ] H) y‖ := by
    intro j y
    simpa only [one_apply_eq_self] using hgap j y
  have hbound := strongLimit_vacuum_bound S (fun _ => (1 : H →L[ℂ] H))
    (boundedExp A τ) (1 : H →L[ℂ] H) hScontract hS hQ hgap' x
  simpa only [one_apply_eq_self] using hbound
