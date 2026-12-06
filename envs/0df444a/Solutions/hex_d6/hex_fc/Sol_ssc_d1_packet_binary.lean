-- Prove2me | solution 1 for ssc_d1_packet_binary
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:20.040283+00:00
-- url     : https://prove2.me/submissions/69885e29-0cd8-4764-b186-2e10449f2e99

import Definitions.hex_cb.hex_4c.Def_SscPacketCodec
namespace PacketBinaryProof
open Ssc.D1
open Ssc.D1.TapeCodec

private theorem readWord (p z : ℕ) (hz : z < 2^p) :
    Ssc.bitsValue ((List.finRange p).map (fun b => z.testBit b.val)) = z := by
  induction p generalizing z with
  | zero =>
    have : z = 0 := by simpa using hz
    simp [this, Ssc.bitsValue]
  | succ p ih =>
    have small : z/2 < 2^p := by rw [pow_succ] at hz; omega
    rw [List.finRange_succ, List.map_cons, List.map_map]
    change (if z.testBit 0 then 1 else 0) + 2 * Ssc.bitsValue
      ((List.finRange p).map (fun b => z.testBit (b.val+1))) = z
    simp only [Nat.testBit_succ, ih _ small, Nat.testBit_zero, decide_eq_true_eq]
    split <;> omega


private theorem natExact : natural.Exact := by
  intro a rest
  induction a with
  | zero => rfl
  | succ a ih =>
    change unaryRead ((List.replicate (a+1) true++[false])++rest)=_
    rw [List.replicate_succ]
    change (unaryRead ((List.replicate a true++[false])++rest)).map _=_
    change unaryRead ((List.replicate a true++[false])++rest)=_ at ih
    rw [ih]
    rfl

private theorem retype {A B : Type} (c : TapeCodec A) (h : c.Exact) (f : B→A) (g : A→B)
    (revertData : ∀ b, g (f b)=b) : (c.contramap f g).Exact := by
  intro b rest
  simp [contramap,h _ _,revertData]

private theorem pairs {A B : Type} {c : TapeCodec A} {d : TapeCodec B} (h : c.Exact) (k : d.Exact) :
    (c.pair d).Exact := by
  rintro ⟨a,b⟩ rest
  simp [pair,List.append_assoc,h _ _,k _ _]

private theorem many {A : Type} {c : TapeCodec A} (h : c.Exact) (xs : List A) (rest : List Bool) :
    items c xs.length (xs.flatMap c.write++rest)=some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [items,List.append_assoc,h _ _,ih]

private theorem lists {A : Type} {c : TapeCodec A} (h : c.Exact) : c.list.Exact := by
  intro xs rest
  simp only [list,List.append_assoc,natExact _ _]
  exact many h xs rest

private theorem vectors {A : Type} {c : TapeCodec A} (h : c.Exact) (n : ℕ) : (c.vector n).Exact := by
  intro v rest
  have run := many h v.toList rest
  simp only [Vector.length_toList] at run
  simp [vector,run,Vector.toArray_toList]

private theorem residueExact (p : ℕ) : (residue p).Exact := by
  intro x rest
  let bits := (List.finRange p).map (fun i => x.val.testBit i.val)
  have len : bits.length=p := by simp [bits]
  have size : p≤(bits++rest).length := by simp [len]
  have read : ((Ssc.bitsValue bits):ZMod (2^p))=x := by
    rw [readWord p x.val x.val_lt,ZMod.natCast_zmod_val]
  have take : (bits++rest).take p=bits := by
    calc
      _ = (bits++rest).take bits.length := by rw [len]
      _ = bits := List.take_left
  have drop : (bits++rest).drop p=rest := by
    calc
      _ = (bits++rest).drop bits.length := by rw [len]
      _ = rest := List.drop_left
  change (if p≤(bits++rest).length then some (((Ssc.bitsValue ((bits++rest).take p)):ZMod (2^p)),(bits++rest).drop p) else none)=_
  rw [if_pos size,take,drop,read]

private theorem packetExact {A : Type} {c : TapeCodec A} (h : c.Exact) (m : ℕ) : (packet c m).Exact := by
  have forms : (form c).Exact := lists (pairs natExact h)
  have rows : (row c m).Exact := retype _ (pairs natExact (pairs forms (vectors h m))) _ _ (by intro x; rfl)
  exact retype _ (pairs (vectors natExact m) (pairs (lists rows) (lists (pairs natExact forms)))) _ _ (by intro x; rfl)

private theorem vectorSize {A : Type} (c : TapeCodec A) {w : ℕ} (size : ∀ x, (c.write x).length=w)
    {n : ℕ} (v : Vector A n) : ((c.vector n).write v).length=n*w := by
  have all (xs : List A) : (xs.flatMap c.write).length=xs.length*w := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [size,ih,Nat.succ_mul,add_comm]
  simpa only [vector,Vector.length_toList] using all v.toList

end PacketBinaryProof

theorem solution (d k p m : ℕ) :
    (Ssc.D1.TapeCodec.block d k p).Exact ∧
    (Ssc.D1.TapeCodec.packet (Ssc.D1.TapeCodec.block d k p) m).Exact ∧
    ∀ x : Ssc.D1.SampleBlock d k p, ((Ssc.D1.TapeCodec.block d k p).write x).length=(k+1)*(d+1)*p := by
  have code := PacketBinaryProof.vectors (PacketBinaryProof.vectors (PacketBinaryProof.residueExact p) (d+1)) (k+1)
  refine ⟨code,PacketBinaryProof.packetExact code m,?_⟩
  intro x
  have single (y : ZMod (2^p)) : ((Ssc.D1.TapeCodec.residue p).write y).length=p := by simp [Ssc.D1.TapeCodec.residue]
  have inner := PacketBinaryProof.vectorSize (Ssc.D1.TapeCodec.residue p) single (n:=d+1)
  simpa only [Ssc.D1.TapeCodec.block,Nat.mul_assoc] using PacketBinaryProof.vectorSize ((Ssc.D1.TapeCodec.residue p).vector (d+1)) inner x
