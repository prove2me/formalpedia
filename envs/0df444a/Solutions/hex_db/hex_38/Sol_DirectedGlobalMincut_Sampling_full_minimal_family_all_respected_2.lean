-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.full_minimal_family_all_respected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:58.039136+00:00
-- url     : https://prove2.me/submissions/ab2cf67e-0504-49f9-9695-7136cce0187e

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
