-- Prove2me | solution 1 for ssc_d1_described_child
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:12.260042+00:00
-- url     : https://prove2.me/submissions/be2d6882-217a-461e-9548-5d20fa0c7974

import Definitions.hex_84.hex_eb.Def_SscBranchSelection
import Theorems.hex_2c.hex_db.Thm_ssc_d1_numbered_child_descent
import Theorems.hex_92.hex_04.Thm_ssc_d1_child_directory_records

open Ssc Ssc.D1

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem solution {I : Input} {entry : Entry I} {d k a u Δ p : ℕ} (w : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) w).Monic) (dim : (wordPolynomial (R:=ℤ) w).natDegree=d+1)
    (coef : ∀i : Fin (d+1),(RingCode.bitVector (p:=p+1) w).get i=((wordPolynomial (R:=ℤ) w).coeff i.val:ZMod (2^(p+1))))
    (D : VisitGraph.Description I entry w mon k) (valid : D.graph.Valid Δ) (pass : (greedyPlan D.graph a Δ valid).Pass I.s u Δ)
    (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a) (t : Grid a) (act : activeShift u t)
    (z : Fin (d+1)→Bool) (g : Fin 64) (xs : List ℕ)
    (edges : D.graph.edges≤I.edges) (tiles : (2^a)^1000≤I.s) (bits : p+1≤I.prec+64*I.edges*I.s) :
    let P := CheckedChild.placement D.graph valid pass
    let L := P.layout t act
    xs.length=(GlobalModeTape.labels (p':=p+1) L).size → (∀j∈xs,j<p+2) →
    ∃H : VisitGraph.Description I entry w mon k,
      NumberedChild.build (VisitGraph.directory D) (List.ofFn w) (DirectoryPlan.layout (VisitGraph.directory D) a)
        (ModeCursorTape.nums xs) D.graph.edges a t.val g.val (p+1) (k+1) (WordOrder.rank z)=VisitGraph.directory H ∧
      H.graph.value=(BranchSelection.lift P mon w (p+1) t act z g xs).value ∧ H.graph.Valid Δ ∧
      8*H.graph.edges≤D.graph.edges ∧ H.graph.left+H.graph.right≤D.graph.left+D.graph.right+Fintype.card (ChildGeometry.Group.Key (e:=D.graph.edges) (a:=a)) := by
  intro P L len small
  let root := GraphRows.root k I entry w mon
  let B := CheckedChild.forShift D.graph valid pass t act g
  let S := NumberedChild.reference (k:=k) (p:=p) B w z t xs
  let lr := (CheckedChild.rows D.graph valid pass t act g).1
  let rr := (CheckedChild.rows D.graph valid pass t act g).2
  let H := BirthDirectory.graph mon D.graph S lr rr
  let refs := BirthDirectory.childRecord mon D.graph S lr rr D.refs
  have props := ssc_d1_numbered_child_descent (p:=p) mon dim w z D.graph valid pass D.refs sound odd t act g xs len small
  have ready := ssc_d1_child_directory_records (s:=I.s) (prec:=I.prec) mon root D.graph S lr rr D.refs dim coef P.injective edges tiles bits D.ready
  refine ⟨⟨H,refs,ready⟩,props.1,props.2.1.trans ?_,props.2.2⟩
  unfold BranchSelection.lift
  simp only [GlobalModeTape.modeWord]
  rfl
