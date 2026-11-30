-- Prove2me | solution 1 for exists_linear_ode_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:38.17837+00:00
-- url     : https://prove2.me/submissions/c9e7c9d3-3387-4d52-92b8-91ab5590c4c2

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_cf.hex_4e.Thm_eqOn_of_linear_ode_Icc
public import Theorems.hex_ad.hex_b9.Thm_exists_linear_ode_Icc

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
theorem _root_.solution {C : ℝ → 𝔸} (hC : ContinuousOn C (Ico 0 1)) :
    ∃ W : ℝ → 𝔸, W 0 = 1 ∧ ∀ t ∈ Ico 0 1, HasDerivWithinAt W (C t * W t) (Ico 0 1) t := by
  have hsol : ∀ b ∈ Ico (0 : ℝ) 1, ∃ S : ℝ → 𝔸, S 0 = 1 ∧
      ∀ t ∈ Icc 0 b, HasDerivAt S (C t * S t) t := fun b hb =>
    exists_linear_ode_Icc hb.1 (hC.mono (Icc_subset_Ico_right hb.2))
  choose! S hS0 hS using hsol
  have hagree : ∀ b₁ ∈ Ico (0 : ℝ) 1, ∀ b₂ ∈ Ico (0 : ℝ) 1, b₁ ≤ b₂ →
      ∀ t ∈ Icc 0 b₁, S b₁ t = S b₂ t := by
    intro b₁ hb₁ b₂ hb₂ h12 t ht
    exact eqOn_of_linear_ode_Icc (hC.mono (Icc_subset_Ico_right hb₁.2))
      (fun s hs => (hS b₁ hb₁ s hs).hasDerivWithinAt)
      (fun s hs => (hS b₂ hb₂ s ⟨hs.1, hs.2.trans h12⟩).hasDerivWithinAt)
      ((hS0 b₁ hb₁).trans (hS0 b₂ hb₂).symm) ht
  set β : ℝ → ℝ := fun t => (t + 1) / 2 with hβ
  have hβmem : ∀ t ∈ Ico (0 : ℝ) 1, β t ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨by simp only [hβ]; linarith [ht.1], by simp only [hβ]; linarith [ht.2]⟩
  have hβle : ∀ t ∈ Ico (0 : ℝ) 1, t ≤ β t := fun t ht => by simp only [hβ]; linarith [ht.2]
  refine ⟨fun t => S (β t) t, ?_, fun t ht => ?_⟩
  · exact hS0 _ (hβmem 0 ⟨le_rfl, one_pos⟩)
  · have hev : (fun s => S (β s) s) =ᶠ[𝓝[Ico 0 1] t] S (β t) := by
      have hlt : t < β t := by simp only [hβ]; linarith [ht.2]
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs hs'
      rcases le_total (β s) (β t) with h | h
      · exact hagree _ (hβmem s hs) _ (hβmem t ht) h s ⟨hs.1, hβle s hs⟩
      · exact (hagree _ (hβmem t ht) _ (hβmem s hs) h s ⟨hs.1, le_of_lt hs'⟩).symm
    have hd := (hS (β t) (hβmem t ht) t ⟨ht.1, hβle t ht⟩).hasDerivWithinAt (s := Ico 0 1)
    exact hd.congr_of_eventuallyEq hev rfl
