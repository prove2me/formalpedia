-- Prove2me | solution 1 for Ning2026AFK.thm4_ii_iii
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T22:42:46.947163+00:00
-- url     : https://prove2.me/submissions/f786ffec-6881-46ce-944a-865c33085836

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs

open Ning2026AFK

theorem solution (k : ℕ) (h : AFKMulti k) : AFKBip k := by
  intro n hn G _hBip hcard
  classical
  set m := G.edgeSet.ncard with hm
  have hcardEq : Fintype.card G.edgeSet = m := by
    rw [hm, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let e := Fintype.equivFinOfCardEq hcardEq
  let ends : Fin m → Sym2 (Fin n) := fun i => (e.symm i).1
  have hends_inj : Function.Injective ends := by
    intro a b hab
    exact e.symm.injective (Subtype.ext hab)
  have hloop : ∀ i, ¬ (ends i).IsDiag := by
    intro i
    exact G.not_isDiag_of_mem_edgeSet (e.symm i).2
  obtain ⟨F, hFne, hFdiv⟩ := h n m hn hcard ⟨ends, hloop⟩
  refine ⟨F.image ends, ?_, hFne.image ends, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_coe.mp hs |> Finset.mem_image.mp
    exact (e.symm i).2
  · intro v
    have hd := hFdiv v
    rw [LMG.deg] at hd
    have hfilter : (F.image ends).filter (fun e => v ∈ e)
        = (F.filter (fun i => v ∈ ends i)).image ends := Finset.filter_image
    rw [hfilter, Finset.card_image_of_injective _ hends_inj]
    exact hd
