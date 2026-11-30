-- Prove2me | solution 1 for Formalism.NOK.gapLagrange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:11:05.508494+00:00
-- url     : https://prove2.me/submissions/8b74a286-156b-402e-9a68-7b7f16bcc749

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_7a.hex_7e.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactBis
import Theorems.hex_c0.hex_4f.Thm_Formalism_NOK_padicInt_dvd_pow_valuation
import Theorems.hex_6e.hex_08.Thm_Formalism_WindowSums_arc_Lagrange
import Theorems.hex_45.hex_fd.Thm_Formalism_WindowSums_arc_WindowSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
open Polynomial
namespace Formalism.NOK
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (V : Type) [AddCommGroup V] [Module ℤ_[ℓ] V]
    (T : Module.End ℤ_[ℓ] V) (c : ℤ → ℤ_[ℓ])
    (hc : ∀ j j', j ≠ j' → c j - c j' ≠ 0 ∧
      PadicInt.valuation (c j - c j') = padicValInt ℓ (j - j'))
    (R₁ R₂ : Finset ℤ) (x : V) (J : ℕ) (a : Fin J → ℤ) (L : Fin J → ℕ) (D E : ℕ)
    (hdisj : Disjoint R₁ R₂)
    (h1 : aeval T (∏ r ∈ R₁, (X - C (c r))) x = 0)
    (h2 : aeval T (∏ r ∈ R₂, (X - C (c r))) x = 0)
    (hwin : ∀ r ∈ R₁ ∪ R₂, ∃ j, a j ≤ r ∧ r < a j + L j)
    (hD : ∀ r ∈ R₁ ∪ R₂, ∀ r' ∈ R₁ ∪ R₂, |r - r'| ≤ D)
    (hE : (∑ j, ((L j : ℝ) / ((ℓ : ℝ) - 1) + Real.logb ℓ D)) ≤ E) :
    ((ℓ : ℤ_[ℓ]) ^ E) • x = 0 := by
  have hsub : R₁ ⊆ R₁ ∪ R₂ := Finset.subset_union_left
  have hinj : Set.InjOn c ((R₁ ∪ R₂ : Finset ℤ) : Set ℤ) := by
    intro m _ m' _ h
    by_contra hne
    exact (hc m m' hne).1 (sub_eq_zero.2 h)
  refine Formalism.WindowSums.arc_Lagrange ℤ_[ℓ] V T (R₁ ∪ R₂) R₁ c ((ℓ : ℤ_[ℓ]) ^ E) x hsub hinj h1 ?_ ?_
  · rw [Finset.union_sdiff_cancel_left hdisj]
    exact h2
  · intro k hk
    have hstep : (∏ m ∈ (R₁ ∪ R₂).erase k, (c k - c m)) ∣
        (ℓ : ℤ_[ℓ]) ^ (∑ m ∈ (R₁ ∪ R₂).erase k, padicValInt ℓ (k - m)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_dvd_prod_of_dvd
      intro m hm
      have hne : k ≠ m := (Finset.ne_of_mem_erase hm).symm
      obtain ⟨h0, hv⟩ := hc k m hne
      rw [← hv]
      exact padicInt_dvd_pow_valuation ℓ h0
    refine hstep.trans (pow_dvd_pow _ ?_)
    obtain ⟨j₀, -⟩ := hwin k hk
    let g : ℤ → Fin J := fun m =>
      if h : m ∈ R₁ ∪ R₂ then Classical.choose (hwin m h) else j₀
    have hg : ∀ m ∈ R₁ ∪ R₂, a (g m) ≤ m ∧ m < a (g m) + L (g m) := by
      intro m hm
      simp only [g, dif_pos hm]
      exact Classical.choose_spec (hwin m hm)
    rw [← Finset.sum_fiberwise ((R₁ ∪ R₂).erase k) g]
    have hj : ∀ j : Fin J,
        ((∑ m ∈ ((R₁ ∪ R₂).erase k).filter (fun m => g m = j), padicValInt ℓ (k - m) : ℕ) : ℝ)
          ≤ (L j : ℝ) / ((ℓ : ℝ) - 1) + Real.logb ℓ D := by
      intro j
      have himg := Finset.sum_image (s := ((R₁ ∪ R₂).erase k).filter (fun m => g m = j))
        (g := fun m : ℤ => k - m) (f := fun i => padicValInt ℓ i)
        (by intro x _ y _ h; simpa using h)
      rw [← himg]
      apply Formalism.WindowSums.arc_WindowSum ℓ (k - a j - L j + 1) (L j) D
      · intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨m, hm, rfl⟩ := hi
        rw [Finset.mem_filter] at hm
        obtain ⟨hm1, hm2⟩ := hm
        have hw := hg m (Finset.mem_of_mem_erase hm1)
        rw [hm2] at hw
        rw [Finset.mem_Ico]
        omega
      · intro h0
        rw [Finset.mem_image] at h0
        obtain ⟨m, hm, hm0⟩ := h0
        have := Finset.ne_of_mem_erase (Finset.mem_filter.1 hm).1
        omega
      · intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨m, hm, rfl⟩ := hi
        exact hD k hk m (Finset.mem_of_mem_erase (Finset.mem_filter.1 hm).1)
    have hsum : ((∑ j, ∑ m ∈ ((R₁ ∪ R₂).erase k).filter (fun m => g m = j),
        padicValInt ℓ (k - m) : ℕ) : ℝ) ≤ E := by
      rw [Nat.cast_sum]
      exact (Finset.sum_le_sum fun j _ => hj j).trans hE
    exact_mod_cast hsum
end Formalism.NOK
