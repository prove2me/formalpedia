-- Prove2me | solution 1 for ssc_d1_input_graph_stack
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:20:00.376452+00:00
-- url     : https://prove2.me/submissions/8f26e76a-1744-4c8a-878d-2a7668adf0ae

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
import Theorems.hex_7a.hex_87.Thm_ssc_d1_selected_block_output
import Theorems.hex_c8.hex_da.Thm_ssc_d1_input_graph_budget
import Theorems.hex_3b.hex_ac.Thm_ssc_d1_graph_stack
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial
private theorem rootMetadata (C b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) {f : Polynomial ℤ}
    (mon : f.Monic) (k : ℕ) (len : I.ell=k+1) (ok : Ssc.D1.Admissible C b I) :
    let G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)) := len ▸ Ssc.D1.rootNetwork I entry mon
    G.Valid (Ssc.D1.degreeLimit I.s) ∧ G.edges=I.edges ∧ G.left=I.left ∧ G.right=I.right := by
  cases I with
  | mk s p ell l r e lp rp ld rd =>
    change ell=k+1 at len
    subst ell
    obtain ⟨_,_,_,_,_,_,_,lh,rh,deg⟩ := ok
    exact ⟨⟨lh,rh,fun i=>deg (.inl i),fun i=>deg (.inr i)⟩,rfl,rfl,rfl⟩

theorem solution (C b : ℕ) (hC : 0<C) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) (admissible : Ssc.D1.Admissible C b I) :
    ∃ (d k : ℕ) (w : Fin (d+1)→Bool) (mon : (Ssc.D1.wordPolynomial (R:=ℤ) w).Monic) (len : I.ell=k+1),
      Ssc.D1.selectModulus (d+1)=some w ∧ d+1=Ssc.D1.extensionDegree C I.s ∧
      let low := fun v=>Ssc.D1.RingCode.bitVector (p:=v) w
      let root : Ssc.D1.PortNetwork (Ssc.D1.integralTower (Ssc.D1.wordPolynomial (R:=ℤ) w) (k+1)) := len ▸ Ssc.D1.rootNetwork I entry mon
      ∀ depth (graphs : Fin (depth+1)→Ssc.D1.PortNetwork (Ssc.D1.integralTower (Ssc.D1.wordPolynomial (R:=ℤ) w) (k+1)))
        (precision : Fin (depth+1)→ℕ),
        (∀ i, Ssc.D1.FiniteCall mon d k I.s low root I.prec i.val (graphs i) (precision i)) →
        ∃ refs : ∀ i : Fin (depth+1), Fin (graphs i).left ⊕ Fin (graphs i).right → Ssc.D1.VertexRecord root.left root.right d k,
          (∀ i j args, (refs i j).value mon low root args=(graphs i).entryOf j args) ∧
          ((List.finRange (depth+1)).flatMap (fun i => (graphs i).frameBits (refs i))).length ≤
            (I.s+(Ssc.D1.encode I).length+2)^(100*C+500) := by
  obtain ⟨d,k,w,mon,len,byDegree,selected,_⟩ := ssc_d1_selected_block_output C b hC I entry admissible
  refine ⟨d,k,w,mon,len,selected,byDegree,?_⟩
  let f := Ssc.D1.wordPolynomial (R:=ℤ) w
  let low := fun v=>Ssc.D1.RingCode.bitVector (p:=v) w
  let root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)) := len ▸ Ssc.D1.rootNetwork I entry mon
  have degree : f.natDegree=d+1 := (ssc_d1_word_polynomial (R:=ℤ) w).2.1
  have coeff (v) (i : Fin (d+1)) : (low v).get i=(f.coeff i.val : ZMod (2^v)) := by
    rw [(ssc_d1_word_polynomial (R:=ℤ) w).2.2]
    change (Vector.ofFn (fun j : Fin (d+1) => if w j then (1:ZMod (2^v)) else 0))[i.val]=_
    simp [Ssc.D1.monicDigit,i.isLt]
  obtain ⟨rootValid,rootEdges,rootLeft,rootRight⟩ := rootMetadata C b I entry mon k len admissible
  change root.edges=I.edges at rootEdges
  change root.left=I.left at rootLeft
  change root.right=I.right at rootRight
  have edgebound : root.edges≤C*I.s := rootEdges.le.trans admissible.2.2.2.2.2.1
  dsimp only
  intro depth graphs precision active
  obtain ⟨refs,exactness,limit⟩ := ssc_d1_graph_stack mon d k I.s C degree low coeff root I.prec rootValid edgebound
    admissible.2.1 depth graphs precision active
  refine ⟨refs,exactness,limit.trans ?_⟩
  rw [rootEdges,rootLeft,rootRight]
  exact ssc_d1_input_graph_budget C I d k byDegree len
