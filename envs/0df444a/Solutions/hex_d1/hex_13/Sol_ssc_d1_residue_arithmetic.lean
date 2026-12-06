-- Prove2me | solution 1 for ssc_d1_residue_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:31.252276+00:00
-- url     : https://prove2.me/submissions/9e468400-4b7c-4347-9edb-10578a2be7a9

import Definitions.hex_34.hex_e9.Def_SscScalarMachine
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec
import Theorems.hex_52.hex_d0.Thm_ssc_tm_residue_product
import Theorems.hex_e0.hex_87.Thm_ssc_tm_residue_add_sub

open Ssc Ssc.D1 Ssc.D1.WordRing

private theorem small (w : List Bool) : bitsValue w<2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih => cases b <;> simp [bitsValue,pow_succ] at * <;> omega

private theorem digits (w : List Bool) :
    (List.finRange w.length).map (fun b=> (bitsValue w).testBit b.val)=w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    have odd : (bitsValue (b::bs))%2=(if b then 1 else 0) := by
      change ((if b then 1 else 0)+2*bitsValue bs)%2=_; cases b <;> simp <;> omega
    have shift : (bitsValue (b::bs))/2=bitsValue bs := by
      change ((if b then 1 else 0)+2*bitsValue bs)/2=_; cases b <;> simp <;> omega
    simp only [List.length_cons,List.finRange_succ,List.map_cons,Fin.val_zero,List.map_map,
      Function.comp_def,Fin.val_succ,Nat.testBit_succ,shift,ih]
    cases b <;> simp_all [Nat.testBit_zero]

private theorem roundTrip (w : List Bool) (p : ℕ) (len : w.length=p) (z : ZMod (2^p))
    (value : (bitsValue w:ZMod (2^p))=z) : w=(TapeCodec.residue p).write z := by
  subst p
  subst z
  simp only [TapeCodec.residue,ZMod.val_natCast,Nat.mod_eq_of_lt (small w),digits]

private theorem readBack (p z : ℕ) (hz : z < 2^p) :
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



theorem solution (p : ℕ) (params : WordCode.Store 11) :
    Implements residues params (RingCode.residues p) (TapeCodec.residue p).write := by
  intro op a b s _ l r
  change s 6=_ at l
  change s 7=_ at r
  have width (x : ZMod (2^p)) : ((TapeCodec.residue p).write x).length=p := by simp [TapeCodec.residue]
  have read (x : ZMod (2^p)) : (bitsValue ((TapeCodec.residue p).write x):ZMod (2^p))=x := by
    change (bitsValue ((List.finRange p).map (fun i=>x.val.testBit i.val)):ZMod (2^p))=x
    rw [readBack p x.val (ZMod.val_lt _),ZMod.natCast_zmod_val]
  have lw : (s 6).length=p := l ▸ width a
  have rw' : (s 7).length=p := r ▸ width b
  have len := lw.trans rw'.symm
  cases op with
  | add =>
    change (basicAdd false).proc.result s 8=_
    rw [basicAddRun _ _ len]
    apply roundTrip _ p ((WordArithmetic.addLength _ _ _ len).trans lw)
    have h := ssc_tm_residue_add_sub false (s 6) (s 7) len
    dsimp only at h
    rw [lw,l,r,read,read] at h
    rw [l,r]
    exact h
  | sub =>
    change (basicAdd true).proc.result s 8=_
    rw [basicAddRun _ _ len]
    apply roundTrip _ p ((WordArithmetic.addLength _ _ _ len).trans lw)
    have h := ssc_tm_residue_add_sub true (s 6) (s 7) len
    dsimp only at h
    rw [lw,l,r,read,read] at h
    rw [l,r]
    exact h
  | mul =>
    let out := (WordProduct.program identityPorts).proc.result s 8
    change out=_
    have h := ssc_tm_residue_product identityPorts s
    change out.length=(s 6).length ∧ (bitsValue out:ZMod (2^(s 6).length))=
      (bitsValue (s 6):ZMod (2^(s 6).length))*(bitsValue (s 7):ZMod (2^(s 6).length)) at h
    obtain ⟨length_,val_⟩ := h
    apply roundTrip out p (length_.trans lw)
    rw [lw,l,r,read,read] at val_
    exact val_
