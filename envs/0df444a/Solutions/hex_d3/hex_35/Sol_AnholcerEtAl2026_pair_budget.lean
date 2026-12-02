-- Prove2me | solution 1 for AnholcerEtAl2026.pair_budget
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:32:19.6258+00:00
-- url     : https://prove2.me/submissions/efb3081b-2153-4601-b140-4d3658b95c89

import Theorems.hex_17.hex_7c.Thm_AnholcerEtAl2026_exact_defect
import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs

namespace AnholcerEtAl2026
open Finset

private theorem next_endpoint_gain {n : ℕ} (w : List (Fin n)) (h : ℕ) (i j : Fin n)
    (hij : i ≠ j) (g y : Fin w.length) (hgy : g < y)
    (hy : w.get y = i ∨ w.get y = j)
    (hmiddle : ∀ s, g < s → s < y → w.get s ≠ i ∧ w.get s ≠ j)
    (hyi : y ∉ lastTurns w h i) (hyj : y ∉ lastTurns w h j) :
    1 ≤ liftGain w h i j g + liftGain w h j i g := by
  classical
  have step (a b : Fin n) (hya : w.get y ≠ a) (hyb : w.get y = b)
      (hykeep : y ∉ lastTurns w h b)
      (hm : ∀ s, g < s → s < y → w.get s ≠ a ∧ w.get s ≠ b) :
      1 ≤ liftGain w h a b g := by
    let early := univ.filter (fun t : Fin w.length => t.val < g.val + 1)
    let late := univ.filter (fun t : Fin w.length => g.val < t.val ∧ t.val < y.val + 1)
    have hgt : g.val < y.val := hgy
    have he : (univ.filter (fun t : Fin w.length => t.val < y.val + 1)) = early ∪ late := by
      ext t
      simp only [early, late, mem_union, mem_filter, mem_univ, true_and]
      omega
    have hd : Disjoint early late := by
      apply disjoint_left.mpr
      intro t ht hu
      simp only [early, late, mem_filter, mem_univ, true_and] at ht hu
      omega
    have hyl : y ∈ late := mem_filter.mpr ⟨mem_univ _, hgt, by omega⟩
    have hlast : (∑ t ∈ late, eps w h a b t) = 1 := by
      rw [sum_eq_single y]
      · have hymem : y ∈ turnsOf w b := mem_filter.mpr ⟨mem_univ _, hyb⟩
        rw [eps, if_neg hya, if_pos ⟨hymem, hykeep⟩]
      · intro t ht hne
        have ht' := (mem_filter.mp ht).2
        have hval : t.val ≠ y.val := fun hh => hne (Fin.ext hh)
        have hmid := hm t ht'.1 (by change t.val < y.val; omega)
        simp only [List.get_eq_getElem] at hmid
        simp [eps, turnsOf, List.get_eq_getElem, hmid.1, hmid.2]
      · intro hy'; exact (hy' hyl).elim
    have hwalk : walk w h a b (y.val + 1) = walk w h a b (g.val + 1) + 1 := by
      unfold walk
      rw [he, sum_union hd, hlast]
    have hu := le_sup' (f := walk w h a b)
      (mem_Icc.mpr ⟨show g.val + 1 ≤ y.val + 1 by omega, y.isLt⟩)
    unfold liftGain
    omega
  have nonneg (a b : Fin n) : 0 ≤ liftGain w h a b g := by
    rw [liftGain, sub_nonneg]
    exact le_sup' (f := walk w h a b) (mem_Icc.mpr ⟨le_rfl, g.isLt⟩)
  rcases hy with hy | hy
  · have hs := step j i (fun h => hij (hy.symm.trans h)) hy hyi (fun s hs ht => (hmiddle s hs ht).symm)
    have hn := nonneg i j
    omega
  · have hs := step i j (fun h => hij (h.symm.trans hy)) hy hyj hmiddle
    have hn := nonneg j i
    omega

private theorem pair_budget_of_exact
    (hexact : ∀ {n : ℕ} (w : List (Fin n)) (i j : Fin n), i ≠ j → (turnsOf w j).Nonempty → ∀ h : ℕ,
      maxDefect w h i j = (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) + Lam w h i j)
    {n : ℕ} (w : List (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (hXi : (turnsOf w i).Nonempty) (hXj : (turnsOf w j).Nonempty) (h : ℕ)
    (hd1 : maxDefect w h i j ≤ 0) (hd2 : maxDefect w h j i ≤ 0) :
    (∑ g ∈ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j),
        (liftGain w h i j g + liftGain w h j i g)) ≤
      ((∑ t ∈ lastTurns w h i, cval w t) + ∑ t ∈ lastTurns w h j, cval w t : ℕ) ∧
    ∀ g y : Fin w.length, w.get g ≠ i → w.get g ≠ j → g < y → (w.get y = i ∨ w.get y = j) →
      (∀ s, g < s → s < y → w.get s ≠ i ∧ w.get s ≠ j) →
      y ∉ lastTurns w h i → y ∉ lastTurns w h j →
      1 ≤ liftGain w h i j g + liftGain w h j i g := by
  refine ⟨?_, ?_⟩
  swap
  · intro g y _ _ hgy hy hm hyi hyj
    exact next_endpoint_gain w h i j hij g y hgy hy hm hyi hyj
  rw [hexact w i j hij hXj h] at hd1
  rw [hexact w j i hij.symm hXi h] at hd2
  rw [Finset.sum_add_distrib, Nat.cast_add]
  have hs : (Finset.univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j)) =
      Finset.univ.filter (fun t : Fin w.length => w.get t ≠ j ∧ w.get t ≠ i) := by
    ext t
    simp only [mem_filter, and_comm]
  conv_lhs =>
    congr
    · skip
    · rw [hs]
  change Lam w h i j + Lam w h j i ≤ _
  omega

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

theorem _root_.solution {n : ℕ} (w : List (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (hXi : (turnsOf w i).Nonempty) (hXj : (turnsOf w j).Nonempty) (h : ℕ)
    (hd1 : maxDefect w h i j ≤ 0) (hd2 : maxDefect w h j i ≤ 0) :
    (∑ g ∈ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j),
        (liftGain w h i j g + liftGain w h j i g) ≤
      ((∑ t ∈ lastTurns w h i, cval w t + ∑ t ∈ lastTurns w h j, cval w t : ℕ) : ℤ)) ∧
    ∀ g y : Fin w.length, w.get g ≠ i → w.get g ≠ j → g < y → (w.get y = i ∨ w.get y = j) →
      (∀ s, g < s → s < y → w.get s ≠ i ∧ w.get s ≠ j) →
      y ∉ lastTurns w h i → y ∉ lastTurns w h j →
      1 ≤ liftGain w h i j g + liftGain w h j i g := by
  exact pair_budget_of_exact AnholcerEtAl2026.exact_defect w i j hij hXi hXj h hd1 hd2

end AnholcerEtAl2026
