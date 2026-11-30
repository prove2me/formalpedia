-- Prove2me | Theorems.hex_14.hex_ba.Thm_PolyTimeMBLG_Monotone_Alg_chooseOut_crucial
-- name    : PolyTimeMBLG.Monotone.Alg.chooseOut_crucial
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:35.835115+00:00
-- url     : https://prove2.me/theorems/14bace15-d48c-5e65-b807-b842ba99e1cc
-- title:
--   Crucial moments: the output is a least-used maximal unmarked word
-- statement:
--   Let $S$ be a list of marked words in $\{0,1\}^n$ such that every upper cover of a marked word is marked (a crucial moment), and let `hist` be any list of words. Then:
--
--   1. $S$ is upward closed: $x\in S$ and $x\preceq y$ imply $y\in S$;
--   2. if some word is unmarked, the output is a word $o\notin S$ all of whose strict upper bounds are marked (a maximal unmarked word), and $o$ occurs in `hist` at most as often as any other maximal unmarked word $w$.
--
--   This is the selection rule of the proof of Theorem 11: at crucial moments output an element of $M$ given the minimum number of times.
-- source:
--   Jimenez, Kozachinskiy, Opazo, Polynomial-Time Mistake-Bounded Language Generation, STOC 2027 submission #402, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/402.pdf, Section 5, proof of Theorem 11, pp. 7-8

import Mathlib
import Definitions.hex_56.hex_f6.Def_PolyTimeMBLG_Monotone_MinCountGenerator

namespace PolyTimeMBLG.Monotone.Alg

theorem chooseOut_crucial {n : ℕ} (S : List (Fin n → Bool)) (hist : List (List Bool))
    (h : (safeCands (S.map List.ofFn)).isEmpty = true) :
    (∀ x ∈ S, ∀ y, x ≤ y → y ∈ S) ∧
    ((∃ y, y ∉ S) → ∃ o : Fin n → Bool, chooseOut n (S.map List.ofFn) hist = List.ofFn o ∧
      o ∉ S ∧ (∀ z, o < z → z ∈ S) ∧
      ∀ w, w ∉ S → (∀ z, w < z → z ∈ S) →
        hist.count (List.ofFn o) ≤ hist.count (List.ofFn w)) := by sorry

end PolyTimeMBLG.Monotone.Alg
