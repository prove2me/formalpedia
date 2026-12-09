-- Prove2me | Theorems.hex_23.hex_ca.Thm_DynApproxIdx_Main_adjacent_dominating_split
-- name    : DynApproxIdx.Main.adjacent_dominating_split
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:02:05.939155+00:00
-- url     : https://prove2.me/theorems/23ca76b5-f1a1-5d0f-b593-189c535df04f
-- title:
--   Two distinct adjacent dominating symbols yield actual run-ending nodes and an optimal edit split
-- statement:
--   If the canonical cover of an exact block along an optimal edit alignment contains two consecutive differently labelled pieces at the selected level, then the actual pattern and full-text layers each have an adjacent matching pair at the same relative offset. The first is a run end in both layers and a member of the prescribed pattern split set for every radius. Its right endpoints give an optimal split of the edit cost.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, original lines 1544–1552, pp. 37–38. The case of two consecutive distinct dominating symbols inside one aligned stiffener.

import Definitions.hex_ba.hex_7c.Def_DynApproxIdx_Main_CommonParseSplit

namespace DynApproxIdx.Main

open PMEdits.Main

/-- Two consecutive different dominating symbols of an intact aligned block
give a concrete run-ending node in both full parses. The pattern node belongs
to the prescribed split set at every radius, and its matched text node splits
the optimal edit cost. This is the first distinct-symbol case of Lemma 7.14. -/
theorem adjacent_dominating_split (P X A B : List ℕ) (u t : ℕ × ℕ) (v alpha : ℕ)
    (ops : List FragmentPass) (PL TL : ℕ → List ParseSymbol)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (pu : u.1 < u.2) (pr : u.2 ≤ P.length) (xt : t.1 < t.2) (xr : t.2 ≤ X.length)
    (copy : frag P u.1 u.2=frag X t.1 t.2)
    (cut : ∀ i < ilen u, ed (frag P 0 (u.2-i)) (frag X 0 (t.2-i))+
      ed (frag P (u.2-i) P.length) (frag X (t.2-i) X.length)=ed P X)
    (two : ∃ head a b tail, fragmentCover 0 ((frag P u.1 u.2).map ParseSymbol.letter) ops=head++a::b::tail ∧
      a.level=v ∧ b.level=v ∧ a.symbol≠b.symbol) :
    ∃ (pi ti p q : ℕ) (x y : ParseSymbol), x≠y ∧ pi∈patternSplitNodes (PL v) alpha ∧
      pi∈layerRunEnds (PL v) ∧ ti∈layerRunEnds (TL v) ∧
      (PL v)[pi]?=some x ∧ (TL v)[ti]?=some x ∧
      (PL v)[pi+1]?=some y ∧ (TL v)[ti+1]?=some y ∧
      (fragmentSpelling ((PL v).take (pi+1))).length=p ∧
      (fragmentSpelling ((TL v).take (ti+1))).length=A.length+q ∧
      u.1 < p ∧ p < u.2 ∧ t.1 < q ∧ q < t.2 ∧ p-u.1=q-t.1 ∧
      ed (frag P 0 p) (frag X 0 q)+ed (frag P p P.length) (frag X q X.length)=ed P X := by sorry

end DynApproxIdx.Main
