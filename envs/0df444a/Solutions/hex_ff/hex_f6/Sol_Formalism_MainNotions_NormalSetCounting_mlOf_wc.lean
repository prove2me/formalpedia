-- Prove2me | solution 1 for Formalism.MainNotions.NormalSetCounting.mlOf_wc
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T22:47:28.840075+00:00
-- url     : https://prove2.me/submissions/7498c06e-d75b-4f0c-9efe-3b433c6cd350

import Definitions.hex_ac.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_RestSpec
import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Set.Monotone

set_option autoImplicit false

noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords

variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ}
  {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}

theorem solution (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card)
    (j : ZMod J) (m : Fin r) :
    mlOf Fr nL j (Fr.fr (segZ j - 1) (r - 1 - m.val)) = ML.wc (j - 1) m := by
  classical
  have frameMono (a : ℤ) : StrictMonoOn (Fr.fr a) (Set.Iic (r - 1)) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    exact hV.2.2.1 a i (by omega)
  have reverseBound (k : Fin r) : r - 1 - k.val ∈ Set.Iic (r - 1) := Nat.sub_le ..
  have previousEnd :
      Fr.fr (segZ j - 1) (r - 1 - m.val) ≤ Fr.fr (segZ j - 1) (r - 1) :=
    (frameMono (segZ j - 1)).monotoneOn (reverseBound m) (Set.mem_Iic.mpr le_rfl)
      (Nat.sub_le ..)
  have notLow : ¬ ∃ l : Fin (nL j),
      Fr.fr (segZ j - 1) (r - 1 - m.val) = llPos Fr (segZ j) l.val := by
    rintro ⟨l, hl⟩
    let low := Fr.LLset (segZ j)
    have indexBound : l.val < (low.sort (· ≤ ·)).length := by
      rw [Finset.length_sort, show low.card = nL j from (hnL j).symm]
      exact l.isLt
    have positionMem : llPos Fr (segZ j) l.val ∈ low := by
      change (low.sort (· ≤ ·)).getD l.val 0 ∈ low
      rw [List.getD_eq_getElem _ _ indexBound]
      exact (Finset.mem_sort _).mp (List.getElem_mem indexBound)
    have positionAfterEnd := (Finset.mem_Ioo.mp (Finset.mem_filter.mp positionMem).1).1
    exact (not_lt_of_ge previousEnd) (by simpa only [hl] using positionAfterEnd)
  have notCurrent : ¬ ∃ k : Fin r,
      Fr.fr (segZ j - 1) (r - 1 - m.val) = Fr.fr (segZ j) (r - 1 - k.val) := by
    rintro ⟨k, hk⟩
    have separated : Fr.fr (segZ j - 1) (r - 1) < Fr.fr (segZ j) 0 := by
      simpa only [sub_add_cancel] using hV.2.2.2.1 (segZ j - 1)
    have firstLe := (frameMono (segZ j)).monotoneOn
      (Set.mem_Iic.mpr (Nat.zero_le _)) (reverseBound k) (Nat.zero_le _)
    exact (ne_of_lt (previousEnd.trans_lt (separated.trans_le firstLe))) hk
  have found : ∃ k : Fin r,
      Fr.fr (segZ j - 1) (r - 1 - m.val) = Fr.fr (segZ j - 1) (r - 1 - k.val) := ⟨m, rfl⟩
  unfold mlOf
  rw [dif_neg notLow, dif_neg notCurrent, dif_pos found]
  have sameIndex := (frameMono (segZ j - 1)).injOn
    (reverseBound m) (reverseBound found.choose) found.choose_spec
  have sameLabel : found.choose = m := by
    apply Fin.ext
    have hm := m.isLt
    have hk := found.choose.isLt
    omega
  rw [sameLabel]
