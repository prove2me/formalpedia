-- Prove2me | solution 1 for CatalyticNC2.translate_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:46:21.512075+00:00
-- url     : https://prove2.me/submissions/00b8ec64-23b7-4f9d-a07a-3f7a73ee7733

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Theorems.hex_55.hex_72.Thm_CatalyticNC2_slab_recursion
open CatalyticNC2

namespace CatalyticNC2.Sol_translate_eq_trace

variable {U : Type*} [AddCommGroup U]

theorem mem_levels (d j : ℕ) (hj : j ∈ fullSchedule d) : 1 ≤ j ∧ j ≤ d := by
  simp only [fullSchedule, passLevels, List.mem_append, List.mem_map, List.mem_range] at hj
  rcases hj with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega

/-- Adding into bank `j` of slab `L` does not change bank `j - 1` of slab `L`. -/
theorem bank_addBank (d L j : ℕ) (hj1 : 1 ≤ j) (u : U) (m : SlabMem U) :
    (m.addBank d L j u).bank L (j - 1) = m.bank L (j - 1) := by
  have h : j - 1 ≠ j := by omega
  unfold SlabMem.addBank
  split_ifs
  · rfl
  · simp [h]

end CatalyticNC2.Sol_translate_eq_trace

open CatalyticNC2.Sol_translate_eq_trace in
theorem solution {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (d : ℕ) (hd : 2 ≤ d) (A : ℕ → ℕ → U → U → U) (T : ℕ → ℕ → U → U) (h0 : U)
    (hbase : ∀ ℓ, 1 ≤ ℓ → ∀ (Y v : U), A ℓ 1 Y v = T ℓ 1 v)
    (haff : ∀ ℓ, 1 ≤ ℓ → ∀ (j : ℕ) (Y r v : U),
      A ℓ j Y v = A ℓ j Y 0 + A ℓ j Y r + A ℓ j Y (r + v))
    (hpivot : ∀ ℓ, 1 ≤ ℓ → ∀ j, 2 ≤ j → ∀ (Y v : U),
      A ℓ j Y v + A ℓ j (Y + T ℓ (j - 1) v) v = T ℓ j v)
    (ℓ : ℕ) (m : SlabMem U) :
    translate d A h0 ℓ m = (slabTrace d ℓ).foldl (fun m p => applyPrim d A h0 p m) m := by
  induction ℓ generalizing m with
  | zero => simp [CatalyticNC2.translate, slabTrace, applyPrim]
  | succ ℓ ih =>
    rw [CatalyticNC2.translate, slabTrace, List.foldl_flatMap]
    apply List.foldl_ext
    intro m j hj
    obtain ⟨hj1, hjd⟩ := mem_levels d j hj
    have hne : j - 1 ≠ d := by omega
    rw [List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    simp only [applyPrim]
    have hY : (CatalyticNC2.translate d A h0 ℓ (m.addBank d (ℓ + 1) j
          (A (ℓ + 1) j (m.readBank d (ℓ + 1) (j - 1)) 0 +
            A (ℓ + 1) j (m.readBank d (ℓ + 1) (j - 1)) (m.buf (ℓ + 1))))).readBank d (ℓ + 1)
          (j - 1) = m.readBank d (ℓ + 1) (j - 1) := by
      rw [slab_recursion d hd A T h0 hbase haff hpivot]
      simp only [SlabMem.readBank, if_neg hne]
      exact bank_addBank d (ℓ + 1) j hj1 _ m
    rw [hY]
