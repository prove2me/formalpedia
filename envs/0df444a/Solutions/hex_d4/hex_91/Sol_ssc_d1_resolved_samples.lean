-- Prove2me | solution 1 for ssc_d1_resolved_samples
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:03.338946+00:00
-- url     : https://prove2.me/submissions/bcd7191d-bbc3-44b3-bbf7-709f96bfc5b9

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Theorems.hex_21.hex_22.Thm_ssc_d1_streamed_point
import Theorems.hex_52.hex_d8.Thm_ssc_d1_physical_grid_return

open Ssc Ssc.D1 Ssc.D1.VisitGeometry Ssc.WordCode Ssc.WordCode.WordFunction

set_option maxRecDepth 7000
set_option maxHeartbeats 700000

theorem solution {I : Input} {entry : Entry I} {d k cutoff Δ} {w : Fin (d+1)→Bool}
    {mon : (wordPolynomial (R:=ℤ) w).Monic} (V : Placed I entry w mon k cutoff Δ)
    (dim : (wordPolynomial (R:=ℤ) w).natDegree=d+1) (irr : Irreducible ((wordPolynomial (R:=ℤ) w).map (Int.castRingHom (ZMod 2))))
    (coef : ∀p (i : Fin (d+1)),(RingCode.bitVector (p:=p) w).get i=((wordPolynomial (R:=ℤ) w).coeff i.val:ZMod (2^p)))
    (sound : TowerFunction.Sound) (hp : 0<V.precision) (enough : V.doc.graph.edges*(2*2^V.P.a-1)<2^(d+1)) :
    let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
    (∀(t : Grid V.P.a) z,(∀h : activeShift V.P.u t,
      SampleStream.value ctx.modulus (NodeFrame.v ctx V.N t.val) ctx.levels (NodeFrame.count ctx V.N t.val) (V.childWord t h z)=V.raw t.val (WordOrder.rank z)) ∧
      (¬activeShift V.P.u t→NodeFrame.zero ctx V.N t.val=V.raw t.val (WordOrder.rank z))) ∧
    NodeFrame.recovery ctx V.N (GridTrace.rows ctx V.N V.raw (2*NodeFrame.half ctx V.N))=VisitGraph.answer V.doc V.precision := by
  classical
  intro ctx
  constructor
  · intro t z
    have eq := ssc_d1_streamed_point mon dim sound w coef V.doc.graph V.P V.precision hp V.calls t z
    dsimp only at eq
    constructor
    · intro h
      rw [dif_pos h] at eq
      rw [V.current,V.count t h,V.sample]
      exact eq
    · intro off
      rw [dif_neg off] at eq
      unfold NodeFrame.zero
      rw [V.current,V.sample]
      exact eq
  · have math := ssc_d1_physical_grid_return mon irr dim w coef V.doc.graph V.P V.precision hp enough V.raw V.sample
    unfold NodeFrame.recovery
    rw [V.table,V.total,V.half,V.edges,←PacketWeights.center V.P.a]
    exact math
