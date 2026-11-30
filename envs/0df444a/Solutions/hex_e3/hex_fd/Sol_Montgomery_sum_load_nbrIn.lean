-- Prove2me | solution 1 for Montgomery.sum_load_nbrIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:32:22.443888+00:00
-- url     : https://prove2.me/submissions/ea7a4ee6-46c9-40ec-90f2-96d3de844acb

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_ef.hex_c2.Thm_Montgomery_nbrIn_subset
public import Theorems.hex_51.hex_93.Thm_Montgomery_load_eq_zero_of_not_adj
public import Theorems.hex_04.hex_b5.Thm_Montgomery_sum_load_part


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) (ψ : Finset V → ℝ) {v : V} {i : Fin r}
    (hi : i ≠ part v) : ∑ u ∈ nbrIn G part v i, load r G ψ v u = vload r G ψ v := by
  rw [← sum_load_part hG ψ v i hi]
  apply sum_subset (nbrIn_subset v i)
  intro u hu hnot
  simp only [nbrIn, P, mem_filter, mem_univ, true_and, not_and] at hu hnot
  have hne : v ≠ u := by
    rintro rfl
    exact hi hu.symm
  exact load_eq_zero_of_not_adj ψ hne fun h => hnot h hu
end Montgomery
