-- Prove2me | solution 1 for AgnosticTNS.Aux.R518.cut_empty_iff_components
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:09:06.573856+00:00
-- url     : https://prove2.me/submissions/546a0c0e-cc47-4a42-bdc0-702838066618

import Mathlib
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open AgnosticTNS

namespace AgnosticTNS.Aux.R518pf

lemma closed_of_cut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h : cut G S = ∅)
    (u v : Fin n) (hu : u ∈ S) (huv : G.Adj u v) : v ∈ S := by
  classical
  by_contra hv
  have hmem : (⟨s(u, v), huv⟩ : G.edgeSet) ∈ cut G S := by
    unfold cut
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, hu, v, hv, rfl⟩
  rw [h] at hmem
  exact absurd hmem (Finset.notMem_empty _)

lemma walk_closed {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h : cut G S = ∅) :
    ∀ (u v : Fin n) (p : G.Walk u v), u ∈ S → v ∈ S := by
  intro u v p
  induction p with
  | nil => exact id
  | cons hadj _ ih => exact fun hu => ih (closed_of_cut G S h _ _ hu hadj)

end AgnosticTNS.Aux.R518pf

open AgnosticTNS.Aux.R518pf in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    cut G S = ∅ ↔ ∀ u ∈ S, ∀ v, G.Reachable u v → v ∈ S := by
  classical
  constructor
  · intro h u hu v ⟨p⟩
    exact walk_closed G S h u v p hu
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    unfold cut at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, hu, v, hv, he'⟩ := he
    have hadj : G.Adj u v := by
      have := e.2
      rw [he'] at this
      exact this
    exact hv (h u hu v hadj.reachable)
