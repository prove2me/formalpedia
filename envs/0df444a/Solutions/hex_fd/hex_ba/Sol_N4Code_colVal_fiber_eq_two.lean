-- Prove2me | solution 1 for N4Code.colVal_fiber_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:50.987931+00:00
-- url     : https://prove2.me/submissions/aff920b7-83c9-4c78-a34e-2da95b3a06e4

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C : Code n} {i : ℕ} (tu tv : Fin n)
    (htu : colVal (C tu) = i) (htv : colVal (C tv) = i) (htne : tu ≠ tv)
    (h2 : count C i = 2) :
    ∀ u : Fin n, colVal (C u) = i → u = tu ∨ u = tv := by
  intro u hu
  by_contra hnot
  have hne1 : u ≠ tu := fun h => hnot (Or.inl h)
  have hne2 : u ≠ tv := fun h => hnot (Or.inr h)
  have hu' : u ∈ (Finset.univ.filter fun v : Fin n => colVal (C v) = i) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ u, hu⟩
  have htu' : tu ∈ (Finset.univ.filter fun v : Fin n => colVal (C v) = i) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ tu, htu⟩
  have htv' : tv ∈ (Finset.univ.filter fun v : Fin n => colVal (C v) = i) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ tv, htv⟩
  have hsub : ({u, tu, tv} : Finset (Fin n)) ⊆
      (Finset.univ.filter fun v : Fin n => colVal (C v) = i) := by
    intro v hv
    simp at hv
    rcases hv with hv | hv | hv
    · subst v; exact hu'
    · subst v; exact htu'
    · subst v; exact htv'
  have hcard3 : 3 ≤ ({u, tu, tv} : Finset (Fin n)).card := by
    have hu_not : u ∉ ({tu, tv} : Finset (Fin n)) := by
      intro hmem
      simp at hmem
      rcases hmem with hmem | hmem
      · exact hne1 hmem
      · exact hne2 hmem
    have h1 : ({u, tu, tv} : Finset (Fin n)).card = ({tu, tv} : Finset (Fin n)).card + 1 := by
      rw [Finset.card_insert_of_notMem hu_not]
    have h2' : ({tu, tv} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by intro hmem; exact htne (by simpa using hmem))]
      simp
    rw [h1, h2']
  have hc : 3 ≤ count C i := by
    simpa [count_eq_card] using le_trans hcard3 (Finset.card_le_card hsub)
  omega
end N4Code
