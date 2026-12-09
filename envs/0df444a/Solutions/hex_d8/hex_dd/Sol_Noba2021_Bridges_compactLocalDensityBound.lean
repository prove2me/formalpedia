-- Prove2me | solution 1 for Noba2021.Bridges.compactLocalDensityBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:21:43.968475+00:00
-- url     : https://prove2.me/submissions/b5da7a26-0f8c-4b3c-85ab-50d4e250ace2

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Noba2021
open scoped BigOperators
set_option autoImplicit false

theorem solution (d : ℝ → ℝ) (S K : Set ℝ)
    (hK : IsCompact K) (hsub : K ⊆ S) (hd : LocBound d S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |d x| ≤ C := by
  classical
  have H (x : K) := hd x (hsub x.2)
  choose ε V hε hV using H
  let U (x : K) := Ioo ((x:ℝ)-ε x) ((x:ℝ)+ε x)
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover U (fun _ => isOpen_Ioo) (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,by
      change x-ε ⟨x,hx⟩ < x ∧ x < x+ε ⟨x,hx⟩
      exact ⟨by linarith [hε ⟨x,hx⟩],by linarith [hε ⟨x,hx⟩]⟩⟩)
  let C := ∑ x ∈ I, max 0 (V x)
  refine ⟨C,Finset.sum_nonneg (fun _ _ => le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨z,hIz,hUz⟩ := mem_iUnion₂.mp (hI hx)
  exact (hV z x ⟨hsub hx,hUz⟩).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_left _ _) hIz))
