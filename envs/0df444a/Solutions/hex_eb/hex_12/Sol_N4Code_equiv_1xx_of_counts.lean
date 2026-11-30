-- Prove2me | solution 1 for N4Code.equiv_1xx_of_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:58.281903+00:00
-- url     : https://prove2.me/submissions/e7fe1282-d99c-4708-b7bf-dc3103c489a3

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_bb.hex_c4.Thm_N4Code_colVal_unique_of_count_one
import Theorems.hex_fd.hex_ba.Thm_N4Code_colVal_fiber_eq_two
import Theorems.hex_9b.hex_9c.Thm_N4Code_equiv_code1xx
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (colX : Column) (i : ℕ)
    (hci : ∀ c : Column, colVal c = i → c = colX)
    (hcolX : colVal colX = i) (hne_i_1 : i ≠ 1)
    (h1 : count C 1 = 1) (hX : count C i = 2)
    (htypes : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = i) :
    Equivalent C (code1xx colX) := by
  have h1pos : 1 ≤ count C 1 := by rw [h1]
  have hXpos : 1 ≤ count C i := by rw [hX]; omega
  rcases exists_col_of_colVal C 1 h1pos with ⟨t1, ht1⟩
  rcases exists_col_of_colVal C i hXpos with ⟨tu, htu⟩
  have hc1 : C t1 = col1 := (colVal_eq_one_iff_col1 (C t1)).mp ht1
  have hcu : C tu = colX := hci (C tu) htu
  have hcardf : (Finset.univ.filter fun t : Fin 3 => colVal (C t) = i).card = 2 := by
    simpa [count_eq_card] using hX
  have htu' : tu ∈ (Finset.univ.filter fun t : Fin 3 => colVal (C t) = i) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ tu, htu⟩
  have hrest : ((Finset.univ.filter fun t : Fin 3 => colVal (C t) = i).erase tu).card = 1 := by
    rw [Finset.card_erase_of_mem htu']
    omega
  have hpos : 0 < ((Finset.univ.filter fun t : Fin 3 => colVal (C t) = i).erase tu).card := by
    rw [hrest]; norm_num
  rcases Finset.card_pos.mp hpos with ⟨tv, htvm⟩
  have htv' : tv ∈ (Finset.univ.filter fun t : Fin 3 => colVal (C t) = i) := (Finset.mem_erase.mp htvm).2
  have htuv : tv ≠ tu := (Finset.mem_erase.mp htvm).1
  have htv : colVal (C tv) = i := (Finset.mem_filter.mp htv').2
  have hcv : C tv = colX := hci (C tv) htv
  have huniq1 : ∀ u : Fin 3, C u = col1 → u = t1 := by
    intro u hu
    have hcvu : colVal (C u) = 1 := by rw [hu]; decide
    exact colVal_unique_of_count_one (C := C) t1 ht1 h1 u hcvu
  have huniqX : ∀ u : Fin 3, C u = colX → u = tu ∨ u = tv := by
    intro u hu
    have hcvu : colVal (C u) = i := by rw [hu, hcolX]
    exact colVal_fiber_eq_two (C := C) tu tv htu htv htuv.symm hX u hcvu
  have hall : ∀ t : Fin 3, C t = col1 ∨ C t = colX := by
    intro t
    rcases htypes t with hv1 | hvi
    · left; exact (colVal_eq_one_iff_col1 (C t)).mp hv1
    · right; exact hci (C t) hvi
  have ht1u : t1 ≠ tu := by
    intro heq
    have hvi : colVal (C t1) = i := by rw [heq]; exact htu
    exact hne_i_1 (hvi.symm.trans ht1)
  have ht1v : t1 ≠ tv := by
    intro heq
    have hvi : colVal (C t1) = i := by rw [heq]; exact htv
    exact hne_i_1 (hvi.symm.trans ht1)
  exact equiv_code1xx C colX t1 tu tv hc1 hcu hcv hall huniq1 huniqX ht1u ht1v htuv.symm
end N4Code
