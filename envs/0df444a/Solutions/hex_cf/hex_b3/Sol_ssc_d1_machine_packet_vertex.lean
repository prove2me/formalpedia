-- Prove2me | solution 1 for ssc_d1_machine_packet_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:19.689907+00:00
-- url     : https://prove2.me/submissions/567eed37-38c0-48ab-8306-f15888a234f9

import Definitions.hex_c1.hex_bd.Def_SscPacketVertex
import Definitions.hex_eb.hex_52.Def_SscModulusSearch
import Theorems.hex_7d.hex_5f.Thm_ssc_d1_leaf_ports
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial
import Theorems.hex_92.hex_ad.Thm_ssc_d1_machine_packet_frozen

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 8192
attribute [local irreducible] PacketHead.prepare PacketInstall.install PacketConvert.routine

/-- A packet vertex is evaluated directly from the bit word of the modulus, its list
of incident edges and the current assignment. The machine recovers both arithmetic
configurations from the stream, clears temporary storage, and returns the next cursor. -/
theorem solution : ∃ D : ℕ,
    ∀ {d k l r n} (p q m : ℕ) (word : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) word).Monic)
    (T : PacketTable (SampleBlock d k (p+1)) m) (ports : List (Fin n)) (x : Fin n→Bool)
    (tail : List Bool) (s : Store PacketInstall.Size) (B : ℕ),
    let f := wordPolynomial (R:=ℤ) word
    let low := RingCode.bitVector (p:=p+1) word
    let ops := RingCode.tower (t:=k) (p+1) low
    let one := RingCode.towerScalar (t:=k) low 1
    let tag := VertexRecord.packet (l:=l) (r:=r) (p+1) m T
    let value := freezeEntry mon (k+1) (p+1) (RingCode.decodeTower f (p+1) (ops.packetAt one T (ports.map x)))
    2≤B → Fits s B → s (PacketInstall.caller 0)=tag.withPorts ports++tail →
    s (PacketInstall.caller 1)=List.ofFn x → s (PacketInstall.caller 8)=List.ofFn word →
    (s (PacketInstall.caller 9)).length=k+1 → (s (PacketInstall.caller 10)).length=q →
    ∃ (t : ℕ) (out : Store PacketInstall.Size), t≤B^D*2^(choiceBits T.rows.length m) ∧
      PacketVertex.routine.Returns (B^D) (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      PacketVertex.Result s out tail ((TapeCodec.block d k q).write
        (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) value))) := by
  obtain ⟨e,frozen⟩ := ssc_d1_machine_packet_frozen
  obtain ⟨D,run⟩ := windowRun PacketInstall.callee PacketInstall.prepare PacketConvert.routine PacketVertex.close
    PacketInstall.poly PacketVertex.closePoly e
  refine ⟨D,?_⟩
  intro d k l r n p q m word mon T ports x tail s B
  dsimp only
  intro big fit raw assignment modulus order width
  let f := wordPolynomial (R:=ℤ) word
  let low := RingCode.bitVector (p:=p+1) word
  let c := TapeCodec.block d k (p+1)
  let tag := VertexRecord.packet (l:=l) (r:=r) (p+1) m T
  let value := freezeEntry mon (k+1) (p+1) (RingCode.decodeTower f (p+1) ((RingCode.tower (t:=k) (p+1) low).packetAt
    (RingCode.towerScalar low 1) T (ports.map x)))
  let ans := (TapeCodec.block d k q).write (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) value))
  let pub := s ∘ PacketInstall.caller
  let a := (Allocation.place PacketInstall.caller PacketHead.prepare).proc.result s
  let start := PacketInstall.prepare.proc.result s
  have ports_ := ssc_d1_leaf_ports tag ports x tail (pub ∘ PacketHead.first) raw assignment
  have head := PacketHead.header d k l r n (p+1) m T ports x tail pub ports_
  have visible : a ∘ PacketInstall.caller=PacketHead.prepare.proc.result pub := by funext i; exact Allocation.atPort _ s _ _
  have head_ : PacketHead.Header (List.ofFn word) (ports.map x) ((TapeCodec.packet c m).write T++tail) (p+1) m q (k+1)
      (a ∘ PacketInstall.caller) := by
    rw [visible]; change PacketHead.Header _ _ _ _ _ _ _ (PacketHead.prepare.proc.result pub)
    change pub 8=List.ofFn word at modulus
    change (pub 9).length=k+1 at order
    change (pub 10).length=q at width
    rwa [modulus,order,width] at head
  have prep := PacketInstall.ready word (ports.map x) _ a head_
  have data := ssc_d1_word_polynomial (R:=ℤ) word
  have coeff (i : Fin (d+1)) : low.get i=(f.coeff i.val:ZMod (2^(p+1))) := by
    rw [show f.coeff i.val=monicDigit word i.val from data.2.2 i.val]
    change (Vector.ofFn (fun j=>if word j then 1 else 0))[i.val]=_
    cases hw : word i <;> simp [monicDigit,i.isLt,hw]
  let post (o : Store PacketConvert.Size) := o (PacketConvert.io 0)=tail ∧ o (PacketConvert.slots 5)=ans
  have call (H : ℕ) (large : 2≤H) (fits : Fits (start ∘ PacketInstall.callee) H) :
      ∃ (t : ℕ) (o : Store PacketConvert.Size), t≤H^e*2^(choiceBits T.rows.length m) ∧
      PacketConvert.routine.Returns (H^e) (ListRegisterProgram.wordStore (start ∘ PacketInstall.callee)) t (ListRegisterProgram.wordStore o) ∧ post o := by
    obtain ⟨t,o,cost,tr,next,out⟩ := frozen mon d k p q m data.2.1 low coeff T (ports.map x) tail
      (start ∘ PacketInstall.callee) H large fits prep.environment prep.stream prep.old prep.current prep.cells
    exact ⟨t,o,cost,tr,next,out⟩
  obtain ⟨t,o,price,trace,h⟩ := run s post big fit (fun H _=>call H)
  exact ⟨t,_,price,trace,PacketVertex.finish s o tail ans h.1 h.2⟩
