-- Prove2me | solution 1 for N4Code.count_words_htrue_weights_1356_w3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:53:57.308685+00:00
-- url     : https://prove2.me/submissions/0c2a3550-dc6c-473c-83e1-3b23ae4cfd86

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_23.hex_fb.Thm_N4Code_colVal_col1
import Theorems.hex_a8.hex_e0.Thm_N4Code_fiber_disjoint_1356
import Theorems.hex_3c.hex_fe.Thm_N4Code_word_eq_iff_ones
import Theorems.hex_d3.hex_44.Thm_N4Code_fiber_card_eq_count
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (t : Fin n) (hcol : C t = col1) (w1 w3 w5 w6 : ℕ) (hw1pos : 1 ≤ w1) :
    ((Finset.univ : Finset (Word n)).filter
      fun y => y t = true ∧ w_i C 1 y = w1 ∧ w_i C 3 y = w3 ∧
        w_i C 5 y = w5 ∧ w_i C 6 y = w6).card =
      Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 3) w3 *
        Nat.choose (count C 5) w5 * Nat.choose (count C 6) w6 := by
  let S : Finset (Word n) := (Finset.univ : Finset (Word n)).filter
    fun y => y t = true ∧ w_i C 1 y = w1 ∧ w_i C 3 y = w3 ∧
      w_i C 5 y = w5 ∧ w_i C 6 y = w6
  let A : Finset (Fin n) := fiber C 1 \ {t}
  let T : Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
    (A.powersetCard (w1 - 1)) ×ˢ ((fiber C 3).powersetCard w3) ×ˢ
      ((fiber C 5).powersetCard w5) ×ˢ ((fiber C 6).powersetCard w6)
  have ht : t ∈ fiber C 1 := by simp [fiber, hcol, colVal_col1]
  have hcardA : A.card = count C 1 - 1 := by
    dsimp [A]
    rw [← Finset.erase_eq, Finset.card_erase_of_mem ht, fiber_card_eq_count C 1]
  have hcardT : T.card = Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 3) w3 *
      Nat.choose (count C 5) w5 * Nat.choose (count C 6) w6 := by
    dsimp [T]
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_powersetCard,
        Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
        hcardA, fiber_card_eq_count C 3, fiber_card_eq_count C 5, fiber_card_eq_count C 6]
    ring
  have hdisj13 : Disjoint (fiber C 1) (fiber C 3) := fiber_disjoint_1356 C (by decide : (1 : ℕ) ≠ 3)
  have hdisj15 : Disjoint (fiber C 1) (fiber C 5) := fiber_disjoint_1356 C (by decide : (1 : ℕ) ≠ 5)
  have hdisj16 : Disjoint (fiber C 1) (fiber C 6) := fiber_disjoint_1356 C (by decide : (1 : ℕ) ≠ 6)
  have hdisj35 : Disjoint (fiber C 3) (fiber C 5) := fiber_disjoint_1356 C (by decide : (3 : ℕ) ≠ 5)
  have hdisj36 : Disjoint (fiber C 3) (fiber C 6) := fiber_disjoint_1356 C (by decide : (3 : ℕ) ≠ 6)
  have hdisj56 : Disjoint (fiber C 5) (fiber C 6) := fiber_disjoint_1356 C (by decide : (5 : ℕ) ≠ 6)
  have hones_split (y : Word n) (hyt : y t = true) :
      onesOn (fiber C 1) y = insert t (onesOn A y) := by
    ext u
    constructor
    · intro hu
      have huf : u ∈ fiber C 1 := (Finset.mem_filter.mp hu).1
      have hut : y u = true := (Finset.mem_filter.mp hu).2
      by_cases hut' : u = t
      · simp [hut']
      · have huA : u ∈ A := by
          simp [A]
          exact ⟨huf, hut'⟩
        have huones : u ∈ onesOn A y := Finset.mem_filter.mpr ⟨huA, hut⟩
        simp [huones]
    · intro hu
      rcases Finset.mem_insert.mp hu with hut' | huA
      · subst u
        exact Finset.mem_filter.mpr ⟨ht, hyt⟩
      · have huA' : u ∈ A := (Finset.mem_filter.mp huA).1
        have huf : u ∈ fiber C 1 := (Finset.mem_sdiff.mp huA').1
        have hut'' : y u = true := (Finset.mem_filter.mp huA).2
        exact Finset.mem_filter.mpr ⟨huf, hut''⟩
  have hnot_t (y : Word n) (hyt : y t = true) : t ∉ onesOn A y := by
    intro htA
    have hmem : t ∈ A := (Finset.mem_filter.mp htA).1
    exact (Finset.mem_sdiff.mp hmem).2 (by simp)
  have hcard : S.card = T.card := by
    dsimp [S, T]
    refine Finset.card_bij
      (fun y _ => (onesOn A y, ⟨onesOn (fiber C 3) y, ⟨onesOn (fiber C 5) y, onesOn (fiber C 6) y⟩⟩)) ?_ ?_ ?_
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hyt, hw1, hw3, hw5, hw6⟩
      have hcardA1 : (onesOn A y).card = w1 - 1 := by
        have hcard1 : (onesOn (fiber C 1) y).card = w1 := by
          rw [← w_i_eq_card_onesOn, hw1]
        rw [hones_split y hyt, Finset.card_insert_of_notMem (hnot_t y hyt)] at hcard1
        omega
      have hcard3 : (onesOn (fiber C 3) y).card = w3 := by
        rw [← w_i_eq_card_onesOn, hw3]
      have hcard5 : (onesOn (fiber C 5) y).card = w5 := by
        rw [← w_i_eq_card_onesOn, hw5]
      have hcard6 : (onesOn (fiber C 6) y).card = w6 := by
        rw [← w_i_eq_card_onesOn, hw6]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨by exact Finset.filter_subset _ _, hcardA1⟩,
          Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨by exact Finset.filter_subset _ _, hcard3⟩,
              Finset.mem_product.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨by exact Finset.filter_subset _ _, hcard5⟩,
                  Finset.mem_powersetCard.mpr ⟨by exact Finset.filter_subset _ _, hcard6⟩⟩⟩⟩
    · intro y hy y' hy' h
      apply (word_eq_iff_ones y y').2
      intro u
      have hyt : y t = true := (Finset.mem_filter.mp hy).2.1
      have hyt' : y' t = true := (Finset.mem_filter.mp hy').2.1
      have hA : onesOn A y = onesOn A y' := congrArg Prod.fst h
      have h3 : onesOn (fiber C 3) y = onesOn (fiber C 3) y' := congrArg (fun g => g.2.1) h
      have h5 : onesOn (fiber C 5) y = onesOn (fiber C 5) y' := congrArg (fun g => g.2.2.1) h
      have h6 : onesOn (fiber C 6) y = onesOn (fiber C 6) y' := congrArg (fun g => g.2.2.2) h
      rcases htypes u with h1' | h3' | h5' | h6'
      · by_cases hut : u = t
        · subst u
          exact ⟨fun _ => hyt', fun _ => hyt⟩
        · have huf : u ∈ fiber C 1 := by simp [fiber, h1']
          constructor
          · intro hyu
            have huA : u ∈ onesOn A y := Finset.mem_filter.mpr ⟨by simp [A]; exact ⟨huf, hut⟩, hyu⟩
            have huA' : u ∈ onesOn A y' := by simpa [hA] using huA
            exact (Finset.mem_filter.mp huA').2
          · intro hy'u
            have huA' : u ∈ onesOn A y' := Finset.mem_filter.mpr ⟨by simp [A]; exact ⟨huf, hut⟩, hy'u⟩
            have huA : u ∈ onesOn A y := by simpa [← hA] using huA'
            exact (Finset.mem_filter.mp huA).2
      · have huf : u ∈ fiber C 3 := by simp [fiber, h3']
        constructor
        · intro hyu
          have hu3 : u ∈ onesOn (fiber C 3) y := Finset.mem_filter.mpr ⟨huf, hyu⟩
          have hu3' : u ∈ onesOn (fiber C 3) y' := by simpa [h3] using hu3
          exact (Finset.mem_filter.mp hu3').2
        · intro hy'u
          have hu3' : u ∈ onesOn (fiber C 3) y' := Finset.mem_filter.mpr ⟨huf, hy'u⟩
          have hu3 : u ∈ onesOn (fiber C 3) y := by simpa [← h3] using hu3'
          exact (Finset.mem_filter.mp hu3).2
      · have huf : u ∈ fiber C 5 := by simp [fiber, h5']
        constructor
        · intro hyu
          have hu5 : u ∈ onesOn (fiber C 5) y := Finset.mem_filter.mpr ⟨huf, hyu⟩
          have hu5' : u ∈ onesOn (fiber C 5) y' := by simpa [h5] using hu5
          exact (Finset.mem_filter.mp hu5').2
        · intro hy'u
          have hu5' : u ∈ onesOn (fiber C 5) y' := Finset.mem_filter.mpr ⟨huf, hy'u⟩
          have hu5 : u ∈ onesOn (fiber C 5) y := by simpa [← h5] using hu5'
          exact (Finset.mem_filter.mp hu5).2
      · have huf : u ∈ fiber C 6 := by simp [fiber, h6']
        constructor
        · intro hyu
          have hu6 : u ∈ onesOn (fiber C 6) y := Finset.mem_filter.mpr ⟨huf, hyu⟩
          have hu6' : u ∈ onesOn (fiber C 6) y' := by simpa [h6] using hu6
          exact (Finset.mem_filter.mp hu6').2
        · intro hy'u
          have hu6' : u ∈ onesOn (fiber C 6) y' := Finset.mem_filter.mpr ⟨huf, hy'u⟩
          have hu6 : u ∈ onesOn (fiber C 6) y := by simpa [← h6] using hu6'
          exact (Finset.mem_filter.mp hu6).2
    · intro g hg
      let y : Word n := fun u => u = t ∨ u ∈ g.1 ∨ u ∈ g.2.1 ∨ u ∈ g.2.2.1 ∨ u ∈ g.2.2.2
      have hg1 : g.1 ∈ A.powersetCard (w1 - 1) := (Finset.mem_product.mp hg).1
      have hg3 : g.2.1 ∈ (fiber C 3).powersetCard w3 :=
        (Finset.mem_product.mp (Finset.mem_product.mp hg).2).1
      have hg5 : g.2.2.1 ∈ (fiber C 5).powersetCard w5 :=
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hg).2).2).1
      have hg6 : g.2.2.2 ∈ (fiber C 6).powersetCard w6 :=
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hg).2).2).2
      have hg1sub : g.1 ⊆ A := (Finset.mem_powersetCard.mp hg1).1
      have hg1card : g.1.card = w1 - 1 := (Finset.mem_powersetCard.mp hg1).2
      have hg3sub : g.2.1 ⊆ fiber C 3 := (Finset.mem_powersetCard.mp hg3).1
      have hg3card : g.2.1.card = w3 := (Finset.mem_powersetCard.mp hg3).2
      have hg5sub : g.2.2.1 ⊆ fiber C 5 := (Finset.mem_powersetCard.mp hg5).1
      have hg5card : g.2.2.1.card = w5 := (Finset.mem_powersetCard.mp hg5).2
      have hg6sub : g.2.2.2 ⊆ fiber C 6 := (Finset.mem_powersetCard.mp hg6).1
      have hg6card : g.2.2.2.card = w6 := (Finset.mem_powersetCard.mp hg6).2
      have hg1sub1 : g.1 ⊆ fiber C 1 := by
        intro u hu
        exact (Finset.mem_sdiff.mp (hg1sub hu)).1
      have hones1 : onesOn (fiber C 1) y = insert t g.1 := by
        ext u
        constructor
        · intro hu
          have huf : u ∈ fiber C 1 := (Finset.mem_filter.mp hu).1
          have hut : y u = true := (Finset.mem_filter.mp hu).2
          have hnot3 : u ∉ fiber C 3 := fun h => (Finset.disjoint_left.mp hdisj13) huf h
          have hnot5 : u ∉ fiber C 5 := fun h => (Finset.disjoint_left.mp hdisj15) huf h
          have hnot6 : u ∉ fiber C 6 := fun h => (Finset.disjoint_left.mp hdisj16) huf h
          simp [y] at hut
          rcases hut with hut | hg1' | hg3' | hg5' | hg6'
          · simp [hut]
          · simp [hg1']
          · exact False.elim (hnot3 (hg3sub hg3'))
          · exact False.elim (hnot5 (hg5sub hg5'))
          · exact False.elim (hnot6 (hg6sub hg6'))
        · intro hu
          rcases Finset.mem_insert.mp hu with hut | hg1'
          · subst u
            exact Finset.mem_filter.mpr ⟨ht, by simp [y]⟩
          · have huf : u ∈ fiber C 1 := hg1sub1 hg1'
            exact Finset.mem_filter.mpr ⟨huf, by simp [y, hg1']⟩
      have hones3 : onesOn (fiber C 3) y = g.2.1 := by
        ext u
        constructor
        · intro hu
          have huf : u ∈ fiber C 3 := (Finset.mem_filter.mp hu).1
          have hut : y u = true := (Finset.mem_filter.mp hu).2
          have hnot1 : u ∉ fiber C 1 := fun h => (Finset.disjoint_left.mp hdisj13) h huf
          have hnot5 : u ∉ fiber C 5 := fun h => (Finset.disjoint_left.mp hdisj35) huf h
          have hnot6 : u ∉ fiber C 6 := fun h => (Finset.disjoint_left.mp hdisj36) huf h
          simp [y] at hut
          rcases hut with hut | hg1' | hg3' | hg5' | hg6'
          · have huf1 : t ∈ fiber C 1 := ht
            subst u
            exact False.elim ((Finset.disjoint_left.mp hdisj13) huf1 huf)
          · exact False.elim (hnot1 (hg1sub1 hg1'))
          · exact hg3'
          · exact False.elim (hnot5 (hg5sub hg5'))
          · exact False.elim (hnot6 (hg6sub hg6'))
        · intro hg3'
          have huf : u ∈ fiber C 3 := hg3sub hg3'
          exact Finset.mem_filter.mpr ⟨huf, by simp [y, hg3']⟩
      have hones5 : onesOn (fiber C 5) y = g.2.2.1 := by
        ext u
        constructor
        · intro hu
          have huf : u ∈ fiber C 5 := (Finset.mem_filter.mp hu).1
          have hut : y u = true := (Finset.mem_filter.mp hu).2
          have hnot1 : u ∉ fiber C 1 := fun h => (Finset.disjoint_left.mp hdisj15) h huf
          have hnot3 : u ∉ fiber C 3 := fun h => (Finset.disjoint_left.mp hdisj35) h huf
          have hnot6 : u ∉ fiber C 6 := fun h => (Finset.disjoint_left.mp hdisj56) huf h
          simp [y] at hut
          rcases hut with hut | hg1' | hg3' | hg5' | hg6'
          · have huf1 : t ∈ fiber C 1 := ht
            subst u
            exact False.elim ((Finset.disjoint_left.mp hdisj15) huf1 huf)
          · exact False.elim (hnot1 (hg1sub1 hg1'))
          · exact False.elim (hnot3 (hg3sub hg3'))
          · exact hg5'
          · exact False.elim (hnot6 (hg6sub hg6'))
        · intro hg5'
          have huf : u ∈ fiber C 5 := hg5sub hg5'
          exact Finset.mem_filter.mpr ⟨huf, by simp [y, hg5']⟩
      have hones6 : onesOn (fiber C 6) y = g.2.2.2 := by
        ext u
        constructor
        · intro hu
          have huf : u ∈ fiber C 6 := (Finset.mem_filter.mp hu).1
          have hut : y u = true := (Finset.mem_filter.mp hu).2
          have hnot1 : u ∉ fiber C 1 := fun h => (Finset.disjoint_left.mp hdisj16) h huf
          have hnot3 : u ∉ fiber C 3 := fun h => (Finset.disjoint_left.mp hdisj36) h huf
          have hnot5 : u ∉ fiber C 5 := fun h => (Finset.disjoint_left.mp hdisj56) h huf
          simp [y] at hut
          rcases hut with hut | hg1' | hg3' | hg5' | hg6'
          · have huf1 : t ∈ fiber C 1 := ht
            subst u
            exact False.elim ((Finset.disjoint_left.mp hdisj16) huf1 huf)
          · exact False.elim (hnot1 (hg1sub1 hg1'))
          · exact False.elim (hnot3 (hg3sub hg3'))
          · exact False.elim (hnot5 (hg5sub hg5'))
          · exact hg6'
        · intro hg6'
          have huf : u ∈ fiber C 6 := hg6sub hg6'
          exact Finset.mem_filter.mpr ⟨huf, by simp [y, hg6']⟩
      have hw1' : w_i C 1 y = w1 := by
        have hnotg : t ∉ g.1 := by
          intro htA
          have hmemA : t ∈ A := hg1sub htA
          exact (Finset.mem_sdiff.mp hmemA).2 (by simp)
        rw [w_i_eq_card_onesOn, hones1, Finset.card_insert_of_notMem hnotg, hg1card]
        omega
      have hw3' : w_i C 3 y = w3 := by
        rw [w_i_eq_card_onesOn, hones3, hg3card]
      have hw5' : w_i C 5 y = w5 := by
        rw [w_i_eq_card_onesOn, hones5, hg5card]
      have hw6' : w_i C 6 y = w6 := by
        rw [w_i_eq_card_onesOn, hones6, hg6card]
      refine ⟨y, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨by simp [y], hw1', hw3', hw5', hw6'⟩⟩
      · have hA' : onesOn A y = g.1 := by
          have hsplit : onesOn A y = onesOn (fiber C 1) y \ {t} := by
            ext u
            constructor
            · intro hu
              have huA : u ∈ A := (Finset.mem_filter.mp hu).1
              have hut : y u = true := (Finset.mem_filter.mp hu).2
              exact Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huA).1, hut⟩, (Finset.mem_sdiff.mp huA).2⟩
            · intro hu
              have hu12 := Finset.mem_sdiff.mp hu
              have hu1 : u ∈ fiber C 1 := (Finset.mem_filter.mp hu12.1).1
              have hut : y u = true := (Finset.mem_filter.mp hu12.1).2
              have hut' : u ≠ t := by
                intro h
                exact hu12.2 (by simp [h])
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hu1, by intro h; exact hut' (Finset.mem_singleton.mp h)⟩, hut⟩
          rw [hsplit, hones1]
          ext u
          simp
          constructor
          · intro hu
            rcases hu with ⟨hut', hne⟩
            rcases hut' with hmem | hmem
            · subst u
              exact False.elim (hne (by simp))
            · exact hmem
          · intro hmem
            refine ⟨Or.inr hmem, ?_⟩
            intro hut
            subst u
            have hmemA : t ∈ A := hg1sub hmem
            exact (Finset.mem_sdiff.mp hmemA).2 (by simp)
        have h3' : onesOn (fiber C 3) y = g.2.1 := hones3
        have h5' : onesOn (fiber C 5) y = g.2.2.1 := hones5
        have h6' : onesOn (fiber C 6) y = g.2.2.2 := hones6
        rw [hA', h3', h5', h6']
  rw [← hcardT, ← hcard]
end N4Code
