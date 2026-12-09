-- Prove2me | Theorems.hex_38.hex_21.Thm_DynApproxIdx_Main_synchronized_dominating_offsets
-- name    : DynApproxIdx.Main.synchronized_dominating_offsets
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:22:27.085115+00:00
-- url     : https://prove2.me/theorems/3821b67b-6b58-5e42-ac57-371b8c335154
-- title:
--   Synchronized dominating nodes and optimal right endpoints in both parses
-- statement:
--   For any exact block of an optimal edit alignment, one set of relative offsets projects onto precisely the two actual dominating-node sets on the pattern and text. Corresponding tokens carry the same symbol. Their exact right endpoints have the same relative offset, and splitting the two strings there preserves the complete optimal edit cost. This holds for every token inside a repeated-symbol canonical piece.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14 and Claim 7.16, lines 1501–1516 and 1530–1555. The synchronized nodes contributed by an exact aligned block, including every token represented by a repeated-symbol piece.

import Definitions.hex_8d.hex_7c.Def_DynApproxIdx_Main_DominatingOffsets

namespace DynApproxIdx.Main

open PMEdits.Main

theorem synchronized_dominating_offsets (P X A B : List ℕ) (u t : ℕ × ℕ) (v : ℕ) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (pu : u.1<u.2) (pr : u.2≤P.length) (xt : t.1<t.2) (xr : t.2≤X.length)
    (copy : frag P u.1 u.2=frag X t.1 t.2)
    (cut : ∀ i < ilen u, ed (frag P 0 (u.2-i)) (frag X 0 (t.2-i))+
      ed (frag P (u.2-i) P.length) (frag X (t.2-i) X.length)=ed P X) :
    let D := blockDominatingOffsets P ops v u
    D=blockDominatingOffsets X ops v t ∧
    blockDominants P ops (PL v) v 0 u=D.image (fun d => fragmentOwner (PL v) (u.1+d)) ∧
    blockDominants X ops (TL v) v A.length t=D.image (fun d => fragmentOwner (TL v) (A.length+t.1+d)) ∧
    ∀ d∈D, ∃ (x : ParseSymbol) (e : ℕ), d<e ∧ e≤ ilen u ∧
      let pi := fragmentOwner (PL v) (u.1+d)
      let ti := fragmentOwner (TL v) (A.length+t.1+d)
      (PL v)[pi]?=some x ∧ (TL v)[ti]?=some x ∧
      (fragmentSpelling ((PL v).take (pi+1))).length=u.1+e ∧
      (fragmentSpelling ((TL v).take (ti+1))).length=A.length+(t.1+e) ∧
      ed (frag P 0 (u.1+e)) (frag X 0 (t.1+e))+
        ed (frag P (u.1+e) P.length) (frag X (t.1+e) X.length)=ed P X := by sorry

end DynApproxIdx.Main
