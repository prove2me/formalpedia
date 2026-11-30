-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.full_minimal_family_all_respected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:51.452247+00:00
-- url     : https://prove2.me/submissions/0f50dce5-6b91-49cd-b3c0-2a4280799c76

import Mathlib
import Theorems.hex_94.hex_22.Thm_DirectedGlobalMincut_Sampling_minimal_cuts_crossing_budget

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e)
    (hfull : (Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)).card = n - 1)
    (T : Finset (Fin m)) (hT : IsTree G r T) :
    ∀ S, IsRootedMinimum G w r S → (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) →
      OneRespects G T S := by
  intro S hS hmin
  have h := (minimal_cuts_crossing_budget G r w hw T hT).2
  rw [hfull] at h
  have h0 : (Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)).filter
      (fun S => ¬ OneRespects G T S) = ∅ := by
    rw [← Finset.card_eq_zero]; omega
  by_contra hno
  have : S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)).filter
      (fun S => ¬ OneRespects G T S) :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hS, hmin⟩, hno⟩
  rw [h0] at this
  simp at this
