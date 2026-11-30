-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_min_cut_recoverable_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:45:07.842682+00:00
-- url     : https://prove2.me/submissions/f85de505-1514-41e3-b4f8-3510320503cb

import Mathlib
import Theorems.hex_62.hex_3a.Thm_DirectedGlobalMincut_Sampling_global_min_cut_recoverable
import Theorems.hex_76.hex_d3.Thm_DirectedGlobalMincut_Sampling_global_min_cut_extremal_exists

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hn : 2 ≤ n) (hpos : ∀ S, IsCut S → 0 < ∑ e ∈ G.enteringArcs S, w e) :
    ∃ T T', IsTree G r T ∧ IsTree (reverseGraph G) r T' ∧
      ∃ S, IsMinimumCut G w S ∧
        ((r ∉ S ∧ OneRespects G T S) ∨
          (r ∈ S ∧ OneRespects (reverseGraph G) T' (Finset.univ \ S))) := by
  obtain ⟨S₀, hS₀⟩ := (global_min_cut_extremal_exists G w hn).1
  refine global_min_cut_recoverable G r w hw (cutWeight G w S₀) (hpos S₀ hS₀.1)
    (fun S hS => hS₀.2 S hS) (fun S hS => le_antisymm (hS.2 S₀ hS₀.1) (hS₀.2 S hS.1))
    ⟨S₀, hS₀⟩
