-- Prove2me | solution 1 for Montgomery.card_ext_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:27:11.562798+00:00
-- url     : https://prove2.me/submissions/e24d97e3-5bd0-4bcb-a52e-1dc03fed3529

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_60.hex_25.Thm_Montgomery_card_sdiff_nbrIn_le

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (t : Finset V) (i : Fin r)
    (ht : ∀ y ∈ t, part y ≠ i) :
    (1 - #t * δ) * n ≤ #(ext G part t i) := by
  have hsub : P part i ⊆ ext G part t i ∪ t.biUnion fun y => P part i \ nbrIn G part y i := by
    intro x hx
    by_cases h : ∀ y ∈ t, G.Adj y x
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
    · push Not at h
      obtain ⟨y, hy, hyx⟩ := h
      refine mem_union_right _ (mem_biUnion.2 ⟨y, hy, mem_sdiff.2 ⟨hx, ?_⟩⟩)
      simp only [nbrIn, mem_filter, mem_univ, true_and, not_and]
      exact fun h _ => hyx h
  have h1 : (n : ℝ) ≤ #(ext G part t i) + ∑ y ∈ t, (#(P part i \ nbrIn G part y i) : ℝ) := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    rw [hD.card_part i] at this
    exact_mod_cast this
  have h3 : ∑ y ∈ t, (#(P part i \ nbrIn G part y i) : ℝ) ≤ ∑ _y ∈ t, δ * n :=
    sum_le_sum fun y hy => card_sdiff_nbrIn_le hD y i (Ne.symm (ht y hy))
  rw [sum_const, nsmul_eq_mul] at h3
  linarith
end Montgomery
