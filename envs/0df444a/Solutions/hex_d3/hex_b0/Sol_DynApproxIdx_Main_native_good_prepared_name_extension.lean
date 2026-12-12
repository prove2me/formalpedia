-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_name_extension
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T11:04:28.232697+00:00
-- url     : https://prove2.me/submissions/700210c1-7a23-42e3-8356-7db04da1dfda

import Definitions.hex_eb.hex_52.Def_DynApproxIdx_Main_NativeGoodPreparedNameExtension

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedNameExtension
open DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.OrderedNameTable

private theorem idxOf_eq_of_get? {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) (i : ℕ) (hn : l.Nodup) (h : l[i]? = some a) : l.idxOf a = i := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero] at h
          cases h
          rw [List.idxOf_cons]
          simp
      | succ i =>
          simp only [List.getElem?_cons_succ] at h
          have hn' : l.Nodup := (List.nodup_cons.mp hn).2
          have hnot : a ≠ b := by
            intro hab
            have hmem : b ∈ l := (List.mem_iff_getElem?).2 ⟨i, by simpa [hab] using h⟩
            exact (List.nodup_cons.mp hn).1 hmem
          have hidx := ih i hn' h
          rw [List.idxOf_cons]
          have hb : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnot)
          simp [hb, hidx]

theorem solution : NativeGoodPreparedNameExtension.Spec := by
  intro R B top wb bo bn row rb i t L e T s u d words L' names prepared oldNames
  let names' : ParseSymbol → ℕ := fun x => L'.idxOf x
  have hp : L <+: L' := prepared.entered.extendsNames
  have hpreserve : ∀ x ∈ L, names' x = names x := by
    intro x hx
    have hstable : L'.idxOf x = L.idxOf x := by
      rw [← List.prefix_iff_eq_append.mp hp, List.idxOf_append]
      simp [hx]
    exact hstable.trans (oldNames x hx).symm
  have hcanonical : ∀ x ∈ L', names' x = L'.idxOf x := by
    intro x hx
    rfl
  let char := ParseSymbol.letter (editLetter e T i)
  have hnamed : L'[u.mem 56]? = some char := by
    simpa [char] using prepared.entered.named
  have hnodup : L'.Nodup := prepared.entered.model.2.1
  have hchar : names' char = u.mem 56 := by
    exact idxOf_eq_of_get? L' char (u.mem 56) hnodup hnamed
  have hmap (n : ℕ) : List.map names' (List.replicate n char) = List.replicate n (u.mem 56) := by
    cases n with
    | zero => simp
    | succ n => simp [hchar]
  rcases prepared.buffers with ⟨_, _, oldSource, newSource⟩
  refine ⟨names', hpreserve, hcanonical, ?_⟩
  refine ⟨hchar, ?_, ?_⟩
  · rw [hmap]
    simpa [char, NativeStartEditDirectory.before, NativeNumericFormation.source] using oldSource
  · rw [hmap]
    simpa [char, NativeStartEditDirectory.after, NativeNumericFormation.source] using newSource
