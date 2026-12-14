-- Prove2me | solution 1 for CatalyticNC2.slabTrace_getElem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:46:20.85607+00:00
-- url     : https://prove2.me/submissions/d1deb146-00de-49f4-823a-be715340d864

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
open CatalyticNC2

namespace CatalyticNC2.Sol_slabTrace_getElem

theorem length_flatMap_const {α β : Type*} (blockOf : α → List β) (blk : ℕ) :
    ∀ (ls : List α), (∀ a ∈ ls, (blockOf a).length = blk) →
      (ls.flatMap blockOf).length = ls.length * blk := by
  intro ls
  induction ls with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.flatMap_cons, List.length_append, ih (fun b hb => h b (by simp [hb])),
      h a (by simp), List.length_cons]
    ring

theorem getElem?_flatMap_const {α β : Type*} (blockOf : α → List β) (blk : ℕ) (hblk : 0 < blk) :
    ∀ (ls : List α), (∀ a ∈ ls, (blockOf a).length = blk) → ∀ i,
      (ls.flatMap blockOf)[i]? = (ls[i / blk]?).bind (fun a => (blockOf a)[i % blk]?) := by
  intro ls
  induction ls with
  | nil => intro _ i; simp
  | cons a l ih =>
    intro h i
    have ha : (blockOf a).length = blk := h a (by simp)
    rw [List.flatMap_cons]
    by_cases hi : i < blk
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp
    · obtain ⟨k, rfl⟩ : ∃ k, i = blk + k := ⟨i - blk, by omega⟩
      rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
        ih (fun b hb => h b (by simp [hb])) k, Nat.add_div_left _ hblk, Nat.add_mod_left]
      simp

theorem length_fullSchedule (d : ℕ) (hd : 2 ≤ d) : (fullSchedule d).length = 4 * d - 4 := by
  simp [fullSchedule, passLevels]; omega

theorem block_len (d ℓ : ℕ) : ∀ a ∈ fullSchedule d,
    (SlabPrim.pre (ℓ + 1) a :: (slabTrace d ℓ ++ [SlabPrim.post (ℓ + 1) a])).length =
      (slabTrace d ℓ).length + 2 := by
  intro a _; simp

theorem length_succ (d ℓ : ℕ) :
    (slabTrace d (ℓ + 1)).length = (fullSchedule d).length * ((slabTrace d ℓ).length + 2) := by
  rw [slabTrace]
  exact length_flatMap_const _ _ _ (block_len d ℓ)

theorem block_get (tr : List SlabPrim) (a b : SlabPrim) (f : ℕ → SlabPrim)
    (hf : ∀ i, i < tr.length → tr[i]? = some (f i)) (r : ℕ) (hr : r < tr.length + 2) :
    (a :: (tr ++ [b]))[r]? =
      some (if r = 0 then a else if r = tr.length + 1 then b else f (r - 1)) := by
  cases r with
  | zero => simp
  | succ n =>
    rw [List.getElem?_cons_succ]
    by_cases hn : n < tr.length
    · rw [List.getElem?_append_left hn, hf n hn]
      have : n ≠ tr.length := by omega
      simp [this]
    · have : n = tr.length := by omega
      subst this
      simp

theorem main (d : ℕ) : ∀ ℓ i, i < (slabTrace d ℓ).length →
    (slabTrace d ℓ)[i]? = some (nthPrim d ℓ i) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro i hi
    simp [slabTrace] at hi
    subst hi
    simp [slabTrace, nthPrim]
  | succ ℓ ih =>
    intro i hi
    rw [length_succ] at hi
    have hq : i / ((slabTrace d ℓ).length + 2) < (fullSchedule d).length := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hi
    have hr : i % ((slabTrace d ℓ).length + 2) < (slabTrace d ℓ).length + 2 :=
      Nat.mod_lt _ (by omega)
    have hgd : (fullSchedule d).getD (i / ((slabTrace d ℓ).length + 2)) 0 =
        (fullSchedule d)[i / ((slabTrace d ℓ).length + 2)] := by
      simp [List.getD_eq_getElem?_getD, hq]
    rw [slabTrace, getElem?_flatMap_const _ ((slabTrace d ℓ).length + 2) (by omega) _
      (block_len d ℓ) i, List.getElem?_eq_getElem hq, Option.bind_some,
      block_get _ _ _ (nthPrim d ℓ) ih _ hr, nthPrim, hgd]

end CatalyticNC2.Sol_slabTrace_getElem

open CatalyticNC2.Sol_slabTrace_getElem in
theorem solution (d : ℕ) (hd : 2 ≤ d) (ℓ i : ℕ) (hi : i < (slabTrace d ℓ).length) :
    (slabTrace d ℓ)[i]? = some (nthPrim d ℓ i) ∧
      (slabTrace d (ℓ + 1)).length = (4 * d - 4) * ((slabTrace d ℓ).length + 2) := by
  refine ⟨main d ℓ i hi, ?_⟩
  rw [length_succ, length_fullSchedule d hd]
