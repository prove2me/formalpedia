-- Prove2me | solution 1 for ssc_d1_machine_packet_choice
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:17.001597+00:00
-- url     : https://prove2.me/submissions/38927a6a-1af9-4101-8074-5eb2dbe637b4

import Definitions.hex_93.hex_7d.Def_SscPacketCallback
import Theorems.hex_a8.hex_d8.Thm_ssc_d1_machine_packet_rows

open Ssc Ssc.D1 Ssc.WordCode Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram
open Ssc.D1.PacketTerm Ssc.D1.PacketCallback

/-- One visit of the outer word counter. It restores the row stream and exponent target,
multiplies the selected row terms, and adds the resulting contribution to the saved sum. -/
theorem solution {v w m : ℕ} {A R : Type} [CommRing R] (K : Kernel v)
    (params : Store v) (ops : RingCode A) (codec : TapeCodec A) (one : A)
    (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w)
    (read : A→R) (alg : ops.Correct read) (unit : read one=1) (inj : Function.Injective read)
    (bits rest word : List Bool) (rows : List (PacketRow A m)) (target : Fin m→ℕ) (dw : ℕ) (sum : A) (s : Store (Scope v))
    (frame : Frame (w:=w) (m:=m) K params ops codec one bits (s ∘ bank v))
    (src : s (fixedPort v 0)=rows.flatMap (TapeCodec.row codec m).write++rest)
    (targets : s (fixedPort v 1)=TargetDebit.encoding (List.ofFn target))
    (count : (s (fixedPort v 2)).length=rows.length) (counter : s (fixedPort v 3)=word)
    (len : word.length=rows.length*dw) (width : (s (bank v (aux v 1))).length=dw)
    (cap : (s (bank v (aux v 4))).length=m+1) (initial : s (bank v (aux v 18))=codec.write sum) :
    let t := (PacketCallback.body K).proc.result s
    ∃ out : A, Frame (w:=w) (m:=m) K params ops codec one bits (t ∘ bank v) ∧ t (bank v (pub v 0))=rest ∧
      t (bank v (aux v 18))=codec.write out ∧ read out=read sum+
        ChunkChoice.contribution (rows.map (PacketSweep.readPair ops one bits read)) dw word target := by
  let p := reset v
  let a := p.proc.result s ∘ bank v
  let pairs := PacketSweep.pairFields dw rows word
  let c := (PacketSweep.loop K).proc.result a
  let z := PacketSweep.value ops one bits (List.ofFn target,one) pairs
  let t := (PacketCallback.body K).proc.result s
  obtain ⟨pointer,tar,how,digits,start⟩ := resetFields s
  have f := resetFrame K params ops codec one bits s frame
  have base : a (pub v 0)=PacketSweep.source codec pairs++rest := by
    rw [show PacketSweep.source codec pairs=rows.flatMap (TapeCodec.row codec m).write from PacketSweep.sourceFields ..]
    exact pointer.trans src
  have num : (a (aux v 17)).length=pairs.length := (congrArg List.length how).trans (count.trans (PacketSweep.lengthFields ..).symm)
  obtain ⟨data,sameWidth⟩ := PacketSweep.fieldBytes dw rows word len
  have raw : a (aux v 0)=PacketSweep.counters pairs++[] := by simpa only [List.append_nil,data,pairs] using digits.trans counter
  have fixedWidth := (congrArg List.length (resetAux s 1 (by decide))).trans width
  have limit := (congrArg List.length (resetAux s 4 (by decide))).trans cap
  have start_ : a (aux v 3)=codec.write one := start.trans frame.unit
  obtain ⟨next,done_,_empty,paid,term⟩ := ssc_d1_machine_packet_rows K params ops codec one valid fixed read alg inj
    bits rest [] pairs dw sameWidth (List.ofFn target) one a f base raw fixedWidth limit (tar.trans targets) (by simp) start_ num
  have same (j : Reg) (d : j∉PacketDigit.program.writes) (ne : j≠17) (nz : j≠3) : c (aux v j)=a (aux v j) := sweepAux K a j d ne nz
  have cap_ : (c (aux v 4)).length=m+1 := (congrArg List.length (same 4 (by decide) (by decide) (by decide))).trans limit
  have old : c (aux v 18)=codec.write sum :=
    (same 18 (by decide) (by decide) (by decide)).trans ((resetAux s 18 (by decide)).trans initial)
  have zlen : z.1.length=m := (PacketSweep.valueLength ops one bits (List.ofFn target,one) pairs).trans (by simp)
  obtain ⟨endFrame,atEnd,total⟩ := PacketGate.run K params ops codec valid one bits read alg inj z.1 z.2 sum c
    next paid zlen cap_ old term
  have proj : t ∘ bank v=(scan K).proc.result a := projected (bank v) (scan K) (p.proc.result s)
  let out := ops.add sum (PacketSweep.score ops z)
  have correct : read (PacketSweep.score ops z)=ChunkChoice.contribution (rows.map (PacketSweep.readPair ops one bits read)) dw word target := by
    have ref := PacketSweep.agrees ops one bits read alg pairs target one
    rw [unit,one_mul] at ref
    exact ref.trans (PacketSweep.referenceFields ops one bits read rows dw word target)
  refine ⟨out,?_,(congrFun proj (pub v 0)).trans (atEnd.trans done_),(congrFun proj (aux v 18)).trans total,?_⟩
  · change Frame (w:=w) (m:=m) K params ops codec one bits (t ∘ bank v); rw [proj]; exact endFrame
  · exact (alg.2.1 _ _).trans (congrArg (fun x=>read sum+x) correct)
