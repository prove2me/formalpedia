-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.rooted_min_cut_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:07.568429+00:00
-- url     : https://prove2.me/submissions/b2370070-9501-4ef1-ba0e-69d2137dd59d

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hn : 2 ≤ n) :
    (∃ S, IsRootedMinimum G w r S) ∧
    (Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
        ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)).Nonempty := by
  -- a rooted cut exists
  have hv : ∃ v : Fin n, v ≠ r := by
    by_contra h
    push Not at h
    have : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
    simp at this; omega
  obtain ⟨v, hvr⟩ := hv
  let R := Finset.univ.filter (fun S : Finset (Fin n) => IsRootedCut r S)
  have hR : R.Nonempty := ⟨{v}, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Finset.singleton_nonempty _, by simpa [eq_comm] using hvr⟩⟩
  obtain ⟨S₀, hS₀R, hS₀⟩ := R.exists_min_image (cutWeight G w) hR
  have hmin : IsRootedMinimum G w r S₀ :=
    ⟨(Finset.mem_filter.1 hS₀R).2, fun U hU => hS₀ U (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩)⟩
  refine ⟨⟨S₀, hmin⟩, ?_⟩
  let F := Finset.univ.filter (fun S' : Finset (Fin n) => IsRootedMinimum G w r S')
  have hF : F.Nonempty := ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin⟩⟩
  obtain ⟨S₁, hS₁F, hS₁⟩ := F.exists_min_image Finset.card hF
  have h1 := (Finset.mem_filter.1 hS₁F).2
  refine ⟨S₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun S' hS' hsub => ?_⟩⟩
  exact Finset.eq_of_subset_of_card_le hsub
    (hS₁ S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩))
