-- Prove2me | solution 1 for ssc_d1_machine_child_frame
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:20:00.354233+00:00
-- url     : https://prove2.me/submissions/6332ed52-d92b-41c8-b89c-bb00a93e5f76

import Definitions.hex_fc.hex_13.Def_SscChildFrameMachine
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

/-- Given the parent directory, the computed layout and the new packet entry records,
a fixed deterministic TM writes the complete ordered child graph in polynomial time and space. -/
theorem solution :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧
      ∀ {l r e a : ℕ} (B : ChildGeometry.Group l r e a) (lp : Fin l→List (Fin e)) (rp : Fin r→List (Fin e))
        (ld : Fin l→List Bool) (rd : Fin r→List Bool)
        (lr : ∀v,∀j∈lp v,B.layout.rowSide j=B.leftColors v) (rr : ∀v,∀j∈rp v,B.layout.colSide j=B.rightColors v)
        (tags : Fin (ChildShape.keyOrder e a).size→List Bool),packetCopies e a*4096^a*2^a≤3*e →
        let x := ChildFrameMachine.request (ChildRows.dir lp rp ld rd) B.tape (packed tags) a B.coord.val B.target.val
        let N := (x.map Ssc.bit).length+2
        ∃t≤N^D,HaltsUsing M (x.map Ssc.bit) (fun y=>y=ChildShape.expected B lp rp ld rd lr rr tags) t (N^D) := by
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_binary_function ChildFrameMachine.compute
  refine ⟨q,M,D,pos,?_⟩
  intro l r e a B lp rp ld rd lr rr tags room
  let x := ChildFrameMachine.request (ChildRows.dir lp rp ld rd) B.tape (packed tags) a B.coord.val B.target.val
  obtain ⟨t,time,halt⟩ := run x
  have eq : ChildFrameMachine.run x=ChildShape.expected B lp rp ld rd lr rr tags :=
    (ChildFrameMachine.decoded ..).trans (ChildShape.correct B lp rp ld rd lr rr tags room)
  rw [eq] at halt
  exact ⟨t,time,halt⟩
