-- Prove2me | solution 1 for ssc_d1_machine_packet_row
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:53.685945+00:00
-- url     : https://prove2.me/submissions/f6e3c19c-d32d-4c9d-85c5-da72f2db365a

import Definitions.hex_79.hex_6c.Def_SscPacketRowRun

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Block Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram
open Ssc.D1.PacketRowMachine

private theorem subtractBase {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (one : A) (bits : List Bool) (i : Option (Fin m)) (s : Store (v+32))
    (f : Frame (w:=w) K params ops enc one bits i s) (base : Reg) (a x : A)
    (left : s (publicPort v base)=enc a) (right : s (publicPort v 12)=enc x) :
    let t := (fromBase K base).proc.result s
    Frame (w:=w) K params ops enc one bits i t ∧ t (publicPort v 0)=s (publicPort v 0) ∧ t (publicPort v 12)=enc (ops.sub a x) := by
  let cmd := Cmd.ring .sub 12 base 12
  let t := (fromBase K base).proc.result s
  have rc := runOne K params ops enc valid (s:=s) (x:=s ∘ publicPort v) ⟨fun _=>rfl,f.config⟩
    (One.ring a x .sub 12 base 12 left right)
  have keep (j : Reg) (ne : j≠12) : t (publicPort v j)=s (publicPort v j) :=
    (call K cmd).frame _ (by rw [callWrites]; exact ne) s
  exact ⟨transfer f rc.settings (fun j h=>keep j (by simp [permanent] at h; aesop)),keep 0 (by decide),
    (rc.visible 12).trans (Function.update_self ..)⟩

/-- Stream one serialized affine packet row and return its requested term at the creation
precision. The next row starts at the returned cursor. The choice can designate the
constant even when the dense vector of modes is empty. -/
theorem solution {v w m : ℕ} {A R : Type} [CommRing R] (K : Kernel v)
    (params : Store v) (ops : RingCode A) (codec : TapeCodec A) (one : A)
    (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w)
    (read : A→R) (alg : ops.Correct read) (inj : Function.Injective read)
    (bits tail : List Bool) (r : PacketRow A m) (i : Option (Fin m)) (s : Store (v+32))
    (frame : Frame (w:=w) K params ops codec.write one bits i s)
    (input : s (publicPort v 0)=(TapeCodec.row codec m).write r++tail) :
    let t := (PacketRowMachine.program K).proc.result s
    Frame (w:=w) K params ops codec.write one bits i t ∧ t (publicPort v 0)=tail ∧
    t (publicPort v 12)=codec.write (component (ops.readRow one bits r) i) := by
  let a := (pre K).proc.result s
  let t := (fetch K).proc.result a
  let z := ops.formAt bits r.columns
  let selected := component (z,r.modes) i
  let positive := bits[r.selectorPort]?.getD false
  obtain ⟨f₁,rem₁,b₁,x₁⟩ := readForm K params ops codec valid fixed one read alg inj bits tail r i s frame input
  obtain ⟨f,rem_,b₂,val⟩ := fetchMode K params ops codec valid fixed one bits tail z r.modes i a f₁ rem₁ x₁
  have flag : t (publicPort v 11)=[positive] := b₂.trans b₁
  have result := WordArithmetic.selectRun (publicPort v 11) (PacketRowMachine.normalize K) t positive [] flag
  change (sign K).proc.result t=(PacketRowMachine.normalize K positive).proc.result t at result
  change Frame (w:=w) K params ops codec.write one bits i ((sign K).proc.result t) ∧
    (sign K).proc.result t (publicPort v 0)=tail ∧ (sign K).proc.result t (publicPort v 12)=_
  rw [result]
  cases b : positive with
  | true =>
    have hit : bits[r.selectorPort]?.getD false=true := b
    simpa only [PacketRowMachine.normalize,if_true,skip,Proc.skip_result,RingCode.readRow,hit] using
      (show Frame (w:=w) K params ops codec.write one bits i t ∧ t (publicPort v 0)=tail ∧
        t (publicPort v 12)=codec.write selected from ⟨f,rem_,val⟩)
  | false =>
    have no : bits[r.selectorPort]?.getD false=false := b
    cases i with
    | none =>
      have nil_ : t (publicPort v 9)=[] := List.length_eq_zero_iff.mp f.index
      have path : (PacketRowMachine.normalize K false).proc.result t=(fromBase K 8).proc.result t := by simp [PacketRowMachine.normalize,branch,Proc.choose,nil_]
      rw [path]
      obtain ⟨h,p,y⟩ := subtractBase K params ops codec.write valid one bits none t f 8 one z f.unit val
      exact ⟨h,p.trans rem_,by simpa [RingCode.readRow,component,no,z] using y⟩
    | some i =>
      have ne : t (publicPort v 9)≠[] := by
        intro nil_; have cnt : (t (publicPort v 9)).length=i.val+1 := f.index
        rw [nil_] at cnt; simp at cnt
      obtain ⟨b,bs,ne_⟩ := List.exists_cons_of_ne_nil ne
      have path : (PacketRowMachine.normalize K false).proc.result t=(fromBase K 3).proc.result t := by
        cases b <;> simp [PacketRowMachine.normalize,branch,Proc.choose,ne_]
      rw [path]
      obtain ⟨h,p,y⟩ := subtractBase K params ops codec.write valid one bits (some i) t f 3 ops.zero (r.modes.get i) f.zero val
      exact ⟨h,p.trans rem_,by
        simp only [RingCode.readRow,no,Bool.false_eq_true,if_false,component]
        rw [show (r.modes.map (fun x=>ops.sub ops.zero x)).get i=ops.sub ops.zero (r.modes.get i) by
          change (r.modes.map _)[i.val]=_; rw [Vector.getElem_map]; rfl]
        exact y⟩
