-- Prove2me | solution 1 for ssc_path_to_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:49.513581+00:00
-- url     : https://prove2.me/submissions/de35bccf-fbbb-4da4-8a99-f8b96e618a7d

import Definitions.hex_28.hex_9f.Def_SscInputs


theorem solution {n : ℕ} (E : Ssc.Arcs (n+1)) (blocks : Finset (Ssc.Arcs (n+1)))
    (hsub : ∀ B ∈ blocks, B ⊆ E)
    (keep : ∀ p : Equiv.Perm (Fin (n+1)), Ssc.pathAlong E p →
      ∃ B ∈ blocks, ∃ r : Equiv.Perm (Fin (n+1)), Ssc.pathAlong B r ∧
        r 0 = p 0 ∧ r (Fin.last n) = p (Fin.last n)) :
    Ssc.Hamiltonian E ↔ ∃ B ∈ blocks, ∃ e ∈ E, Ssc.Hamiltonian (insert e B) := by
  constructor
  · rintro ⟨p, hp, close⟩
    obtain ⟨B, hB, r, hr, hfirst, hlast⟩ := keep p hp
    let e := (p (Fin.last n), p 0)
    refine ⟨B, hB, e, close, r, fun i => Finset.mem_insert_of_mem (hr i), ?_⟩
    rw [hfirst, hlast]
    exact Finset.mem_insert_self _ _
  · rintro ⟨B, hB, e, he, r, hr, close⟩
    have incl : insert e B ⊆ E := Finset.insert_subset he (hsub B hB)
    exact ⟨r, fun i => incl (hr i), incl close⟩
