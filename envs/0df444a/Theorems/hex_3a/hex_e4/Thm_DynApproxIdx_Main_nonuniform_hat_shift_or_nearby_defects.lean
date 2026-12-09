-- Prove2me | Theorems.hex_3a.hex_e4.Thm_DynApproxIdx_Main_nonuniform_hat_shift_or_nearby_defects
-- name    : DynApproxIdx.Main.nonuniform_hat_shift_or_nearby_defects
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:00:19.428358+00:00
-- url     : https://prove2.me/theorems/3ae4bc24-3fa3-58ba-b7e7-6ae4db92a65f
-- title:
--   The full nonuniform far case gives a shifted occurrence or two actual nearby defect tokens
-- statement:
--   For every balanced occurrence and radius exceeding both the coverage bound and four times the edit threshold, there is a synchronized split, a real occurrence strictly less than the pattern length to the right with no greater edit cost, or two certified nearby nonshared symbols, one from each actual parse layer. The same ordered dominating marks and coverage bounds hold in every alternative.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, pp. 39–40, original lines 1577–1586 and 1595–1597. The far case of an actual nonuniform occurrence hat.

import Definitions.hex_57.hex_ef.Def_DynApproxIdx_Main_NearbyParseDefects

namespace DynApproxIdx.Main

open PMEdits.Main

theorem nonuniform_hat_shift_or_nearby_defects (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+ed P X)*(2*ops.length+1)+ed P X < alpha) (periods : 4*k<alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let p:=PL v
      let t:=TL v
      let PS:=alignedDominants P ops p v 0 J
      let TS:=alignedDominants X ops t v A.length T
      let text:=A++X++B
      OrderedDominatingMarks P X A (PL v) (TL v) PS TS (alignedStiffenerMarks P ops v J T) ((I.length+ed P X)*(2*ops.length+1)+ed P X) ∧
      (StiffenerRunSplit P X A p t PS TS alpha ∨
        (∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          ed P (frag text start (start+X.length)) ≤ ed P X ∧ start∈Occ k P text) ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, p[i]?=some x) ∧ (∀ i∈TS, t[i]?=some x) ∧
          let first:=fragmentOwner t A.length
          let last:=fragmentOwner t (A.length+(X.length-1))
          t[last+1]?=some x ∧ alpha ≤ last-first+1 ∧
            (∀ j<alpha, t[first+j]?=some x ∧ t[last-j]?=some x) ∧ NearbyParseDefects P X A p t x k) := by sorry

end DynApproxIdx.Main
