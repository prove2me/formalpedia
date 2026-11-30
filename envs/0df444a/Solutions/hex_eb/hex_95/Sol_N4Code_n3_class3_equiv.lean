-- Prove2me | solution 1 for N4Code.n3_class3_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:38.270256+00:00
-- url     : https://prove2.me/submissions/c5d974ae-7259-4c25-ad53-1c729b82e55b

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_bb.hex_c4.Thm_N4Code_colVal_unique_of_count_one
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_ab.hex_cc.Thm_N4Code_colVal_eq_seven_iff_col7
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (h : ClassIII C) :
    Equivalent C code135 ∨ Equivalent C code136 := by
  rcases h with ⟨htot, hpar⟩
  rcases hpar with hIIIa | hIIIb
  · rcases hIIIa with ⟨h1, h7, h6, h3e, h5o⟩
    have htot' : count C 1 + count C 3 + count C 5 + count C 6 + count C 7 = 3 := by
      unfold totalCounts at htot
      simp [Finset.sum_insert] at htot
      omega
    rcases h3e with ⟨a, ha⟩
    rcases h5o with ⟨b, hb⟩
    have h3z : count C 3 = 0 := by omega
    have h5 : count C 5 = 1 := by omega
    have htypes : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 5 ∨ colVal (C t) = 7 := by
      intro t
      have htot17 : totalCounts C ({1, 5, 7} : Finset ℕ) = 3 := by
        unfold totalCounts
        simp [Finset.sum_insert]
        omega
      simpa [Finset.mem_insert, Finset.mem_singleton] using
        (colVal_mem_of_totalCounts C ({1, 5, 7} : Finset ℕ) htot17 t)
    rcases exists_col_of_colVal C 1 (by rw [h1]) with ⟨t1, ht1⟩
    rcases exists_col_of_colVal C 5 (by rw [h5]) with ⟨t5, ht5⟩
    rcases exists_col_of_colVal C 7 (by rw [h7]) with ⟨t7, ht7⟩
    have huniq1 : ∀ u : Fin 3, colVal (C u) = 1 → u = t1 := colVal_unique_of_count_one (C := C) t1 ht1 h1
    have huniq5 : ∀ u : Fin 3, colVal (C u) = 5 → u = t5 := colVal_unique_of_count_one (C := C) t5 ht5 h5
    have huniq7 : ∀ u : Fin 3, colVal (C u) = 7 → u = t7 := colVal_unique_of_count_one (C := C) t7 ht7 h7
    have htri : ∀ t : Fin 3, t = t1 ∨ t = t5 ∨ t = t7 := by
      intro t
      rcases htypes t with hv1 | hv5 | hv7
      · left; exact huniq1 t hv1
      · right; left; exact huniq5 t hv5
      · right; right; exact huniq7 t hv7
    let posOf : ℕ → Fin 3 := fun i => if i = 1 then ⟨0, by decide⟩ else if i = 5 then ⟨1, by decide⟩ else ⟨2, by decide⟩
    let toFun : Fin 3 → Fin 3 := fun t => posOf (colVal (C t))
    let invFun : Fin 3 → Fin 3 := fun j => if j.val = 0 then t1 else if j.val = 1 then t5 else t7
    let p : Fin 3 ≃ Fin 3 :=
      { toFun := toFun
        invFun := invFun
        left_inv := by
          intro t
          rcases htri t with ht1c | ht5c | ht7c
          · subst t; simp [toFun, invFun, posOf, ht1]
          · subst t; simp [toFun, invFun, posOf, ht5]
          · subst t; simp [toFun, invFun, posOf, ht7]
        right_inv := by
          intro j
          fin_cases j
          · simp [toFun, invFun, posOf, ht1]
          · simp [toFun, invFun, posOf, ht5]
          · simp [toFun, invFun, posOf, ht7] }
    have heq : Equivalent C code135 := by
      refine ⟨Equiv.refl (Fin 4), p, fun _ => false, ?_⟩
      intro t
      rcases htri t with ht1c | ht5c | ht7c
      · subst t
        have hp : p t1 = ⟨0, by decide⟩ := by simp [p, toFun, posOf, ht1]
        have hc : C t1 = col1 := (colVal_eq_one_iff_col1 (C t1)).mp ht1
        simp [code135, hp, hc]
        change col1 = col1
        rfl
      · subst t
        have hp : p t5 = ⟨1, by decide⟩ := by simp [p, toFun, posOf, ht5]
        have hc : C t5 = col5 := (colVal_eq_five_iff_col5 (C t5)).mp ht5
        simp [code135, hp, hc]
        change col5 = col5
        rfl
      · subst t
        have hp : p t7 = ⟨2, by decide⟩ := by simp [p, toFun, posOf, ht7]
        have hc : C t7 = col7 := (colVal_eq_seven_iff_col7 (C t7)).mp ht7
        simp [code135, hp, hc]
        change col7 = col7
        rfl
    exact Or.inl heq
  · rcases hIIIb with ⟨h1, h5, h7, h3o, h6o⟩
    have htot' : count C 1 + count C 3 + count C 5 + count C 6 + count C 7 = 3 := by
      unfold totalCounts at htot
      simp [Finset.sum_insert] at htot
      omega
    rcases h3o with ⟨a, ha⟩
    rcases h6o with ⟨b, hb⟩
    have h3 : count C 3 = 1 := by omega
    have h6 : count C 6 = 1 := by omega
    have htypes : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 6 := by
      intro t
      have htot136 : totalCounts C ({1, 3, 6} : Finset ℕ) = 3 := by
        unfold totalCounts
        simp [Finset.sum_insert]
        omega
      simpa [Finset.mem_insert, Finset.mem_singleton] using
        (colVal_mem_of_totalCounts C ({1, 3, 6} : Finset ℕ) htot136 t)
    rcases exists_col_of_colVal C 1 (by rw [h1]) with ⟨t1, ht1⟩
    rcases exists_col_of_colVal C 3 (by rw [h3]) with ⟨t3, ht3⟩
    rcases exists_col_of_colVal C 6 (by rw [h6]) with ⟨t6, ht6⟩
    have huniq1 : ∀ u : Fin 3, colVal (C u) = 1 → u = t1 := colVal_unique_of_count_one (C := C) t1 ht1 h1
    have huniq3 : ∀ u : Fin 3, colVal (C u) = 3 → u = t3 := colVal_unique_of_count_one (C := C) t3 ht3 h3
    have huniq6 : ∀ u : Fin 3, colVal (C u) = 6 → u = t6 := colVal_unique_of_count_one (C := C) t6 ht6 h6
    have htri : ∀ t : Fin 3, t = t1 ∨ t = t3 ∨ t = t6 := by
      intro t
      rcases htypes t with hv1 | hv3 | hv6
      · left; exact huniq1 t hv1
      · right; left; exact huniq3 t hv3
      · right; right; exact huniq6 t hv6
    let posOf : ℕ → Fin 3 := fun i => if i = 1 then ⟨0, by decide⟩ else if i = 3 then ⟨1, by decide⟩ else ⟨2, by decide⟩
    let toFun : Fin 3 → Fin 3 := fun t => posOf (colVal (C t))
    let invFun : Fin 3 → Fin 3 := fun j => if j.val = 0 then t1 else if j.val = 1 then t3 else t6
    let p : Fin 3 ≃ Fin 3 :=
      { toFun := toFun
        invFun := invFun
        left_inv := by
          intro t
          rcases htri t with ht1c | ht3c | ht6c
          · subst t; simp [toFun, invFun, posOf, ht1]
          · subst t; simp [toFun, invFun, posOf, ht3]
          · subst t; simp [toFun, invFun, posOf, ht6]
        right_inv := by
          intro j
          fin_cases j
          · simp [toFun, invFun, posOf, ht1]
          · simp [toFun, invFun, posOf, ht3]
          · simp [toFun, invFun, posOf, ht6] }
    have heq : Equivalent C code136 := by
      refine ⟨Equiv.refl (Fin 4), p, fun _ => false, ?_⟩
      intro t
      rcases htri t with ht1c | ht3c | ht6c
      · subst t
        have hp : p t1 = ⟨0, by decide⟩ := by simp [p, toFun, posOf, ht1]
        have hc : C t1 = col1 := (colVal_eq_one_iff_col1 (C t1)).mp ht1
        simp [code136, hp, hc]
        change col1 = col1
        rfl
      · subst t
        have hp : p t3 = ⟨1, by decide⟩ := by simp [p, toFun, posOf, ht3]
        have hc : C t3 = col3 := (colVal_eq_three_iff_col3 (C t3)).mp ht3
        simp [code136, hp, hc]
        change col3 = col3
        rfl
      · subst t
        have hp : p t6 = ⟨2, by decide⟩ := by simp [p, toFun, posOf, ht6]
        have hc : C t6 = col6 := (colVal_eq_six_iff_col6 (C t6)).mp ht6
        simp [code136, hp, hc]
        change col6 = col6
        rfl
    exact Or.inr heq
end N4Code
