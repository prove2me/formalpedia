-- Prove2me | Theorems.hex_15.hex_2b.Thm_DynApproxIdx_Main_uniform_hat_shift_occurrence
-- name    : DynApproxIdx.Main.uniform_hat_shift_occurrence
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:40:24.687407+00:00
-- url     : https://prove2.me/theorems/152b1705-09be-5b90-9b18-b9a67ba09ad3
-- title:
--   A uniform occurrence hat yields a certified rightward occurrence in the full text
-- statement:
--   For every balanced occurrence, either an actual synchronized run anchor gives an optimal split, a new strictly rightward member of the formal occurrence set has exactly the original occurrence word, or the occurrence hat is genuinely nonuniform and has the explicit periodic boundary data of Claim 7.17. The positive shift is smaller than the pattern length and the shifted end stays in the full text, including when both original endpoints cut through tokens.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, original lines 1573–1577. A uniform occurrence hat followed by its common symbol yields an actual equal text occurrence strictly less than the pattern length to the right.

import Definitions.hex_4e.hex_7d.Def_DynApproxIdx_Main_SingleSymbolHat

namespace DynApproxIdx.Main

open PMEdits.Main

theorem uniform_hat_shift_occurrence (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+ed P X)*(2*ops.length+1)+ed P X < alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      let text := A++X++B
      (StiffenerRunSplit P X A (PL v) (TL v) PS TS alpha ∨
        (∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          frag text start (start+X.length)=X ∧ start∈Occ k P text) ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, (PL v)[i]?=some x) ∧ (∀ i∈TS, (TL v)[i]?=some x) ∧
          let first:=fragmentOwner (TL v) A.length
          let last:=fragmentOwner (TL v) (A.length+(X.length-1))
          (TL v)[last+1]?=some x ∧ (∃ i, first ≤ i ∧ i ≤ last ∧ (TL v)[i]?≠some x) ∧
          alpha ≤ last-first+1 ∧ ∀ j<alpha, (TL v)[first+j]?=some x ∧ (TL v)[last-j]?=some x) := by sorry

end DynApproxIdx.Main
