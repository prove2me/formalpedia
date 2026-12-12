-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_canonical_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:27:02.361562+00:00
-- url     : https://prove2.me/submissions/af446db9-e201-430d-8b78-bd4c199a5a46

import Definitions.hex_f1.hex_b4.Def_DynApproxIdx_Main_NativeGoodEmptyCanonicalWindow
import Theorems.hex_3a.hex_2b.Thm_DynApproxIdx_Main_native_good_prepared_first_patch_window
import Theorems.hex_07.hex_2c.Thm_DynApproxIdx_Main_native_good_prepared_canonical_window_words

open DynApproxIdx.Main
open NativeGoodEmptyCanonicalWindow NativeGoodCanonicalEditStartPrepared NativeGoodTextImage
open NativeGoodPreparedCanonicalWindowWords NativeGoodPreparedFirstPatchWindow
open NativeLetterIngress NativeStartEditDirectory NativeNumericFormation
open NativePatchRelay
open OrderedNameTable LocalParseSplice RangeTree.RAM

private theorem idxOf_eq_of_get? {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) (i : ℕ) (hn : l.Nodup) (h : l[i]? = some a) :
    l.idxOf a = i := by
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

theorem solution : NativeGoodEmptyCanonicalWindow.Spec := by
  intro w sc M X E N C D H U ops arenas coins m image
  intro R B top wb bo bn row rb i e s u d words L' prepared parseNames
  obtain ⟨pre, suf, oldText, newText, _, _⟩ :=
    native_good_prepared_first_patch_window w sc M X E N C D H U ops arenas [] [] coins m
      image R B top wb bo bn row rb i none [] e s u d words L' prepared
  obtain ⟨oldWords, newWords⟩ :=
    native_good_prepared_canonical_window_words R B top wb bo bn row rb i none [] e []
      s u d words L' prepared
  let name' : ParseSymbol → ℕ := fun x => L'.idxOf x
  let char := ParseSymbol.letter (NativeLetterIngress.editLetter e [] i)
  have named : L'[u.mem 56]? = some char := by
    simpa [char] using prepared.entered.named
  have nodup : L'.Nodup := prepared.entered.model.2.1
  have charName : name' char = u.mem 56 := by
    dsimp [name']
    exact idxOf_eq_of_get? L' char (u.mem 56) nodup named
  refine ⟨⟨pre, suf, oldText, newText⟩, ?_⟩
  refine ⟨name', ?_, ?_, ?_⟩
  · intro x hx
    simp at hx
  · intro x hx
    rfl
  · change name' char = u.mem 56 ∧
      wordsAt d.mem bo (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.oldLength char))) ∧
      wordsAt d.mem bn (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.newLength char)))
    exact ⟨charName, oldWords, newWords⟩
