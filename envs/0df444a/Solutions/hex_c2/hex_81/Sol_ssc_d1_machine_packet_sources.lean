-- Prove2me | solution 1 for ssc_d1_machine_packet_sources
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:37.401831+00:00
-- url     : https://prove2.me/submissions/34d8366b-3def-4297-9354-0cb892d63389

import Definitions.hex_13.hex_59.Def_SscSourceRun

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Block Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram
open Ssc.D1.SourceMachine

private theorem unroll {v} (i : Fin v) (b : Block v) (h : i∉b.writes) (s : Store v) (bit : Bool) (tail : List Bool)
    (eq : s i=bit::tail) : (times i b h).proc.result s=(times i b h).proc.result (b.proc.result (Function.update s i tail)) :=
  (Proc.repeat_step i b.proc (b.frame i h) s bit tail eq).1

attribute [local irreducible] SourceMachine.factor

private theorem many {v w A R} [CommRing R] (K : Kernel v) (params : Store v) (ops : RingCode A) (c : TapeCodec A)
    (valid : Implements K params ops c.write) (fixed : ∀x,(c.write x).length=w) (read : A→R) (alg : ops.Correct read)
    (bits rest : List Bool) (xs : List (ℕ×PortForm A)) (acc : A) (s : Store (v+32))
    (f : Frame (w:=w) K params ops c bits s) (raw : s (publicPort v 0)=xs.flatMap (sourceBytes c)++rest)
    (initial : s (publicPort v 20)=c.write acc) (count : (s (publicPort v 10)).length=xs.length) :
    let t := (factors K).proc.result s
    ∃ z : A,Frame (w:=w) K params ops c bits t ∧ t (publicPort v 0)=rest ∧ t (publicPort v 20)=c.write z ∧
      read z=read acc*(xs.map (weight ops read bits)).prod := by
  have safe := factorWrites K 10 (by decide)
  induction xs generalizing s acc with
  | nil =>
    have h : (factors K).proc.result s=s := (Proc.repeat_empty _ _ ((factor K).frame _ safe) s (List.length_eq_zero_iff.mp count)).1
    dsimp only; rw [h]
    exact ⟨acc,f,by simpa using raw,initial,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,form⟩ := x
    obtain ⟨bit,bs,eq⟩ := List.exists_cons_of_ne_nil (l:=s (publicPort v 10)) (by intro nil_; simp [nil_] at count)
    let a := Function.update s (publicPort v 10) bs
    let t := (factor K).proc.result a
    have rep : (factors K).proc.result s=(factors K).proc.result t := unroll _ _ safe s bit bs eq
    have keep (j : Reg) (ne : j≠10) : a (publicPort v j)=s (publicPort v j) := Function.update_of_ne ((publicPort v).injective.ne ne) ..
    have frame : Frame (w:=w) K params ops c bits a :=
      ⟨fun j hj=>(Function.update_of_ne (ip j 10) _ _).trans (f.env j hj),(keep 1 (by decide)).trans f.args,
        (congrArg List.length (keep 2 (by decide))).trans f.width,(keep 3 (by decide)).trans f.zero⟩
    have input : a (publicPort v 0)=sourceBytes c (n,form)++(xs.flatMap (sourceBytes c)++rest) := by
      simpa only [List.flatMap_cons,List.append_assoc] using (keep 0 (by decide)).trans raw
    obtain ⟨val,next,src,out,value⟩ := single K params ops c valid fixed read alg bits (xs.flatMap (sourceBytes c)++rest)
      n form acc a frame input ((keep 20 (by decide)).trans initial)
    have ct : t (publicPort v 10)=bs := ((factor K).frame _ safe a).trans (Function.update_self (publicPort v 10) bs s)
    have sz : (t (publicPort v 10)).length=xs.length := by rw [ct]; simpa [eq] using count
    obtain ⟨z,last,done_,result,exact_⟩ := ih val t next src out sz
    dsimp only; rw [rep]
    exact ⟨z,last,done_,result,by rw [exact_,value,List.map_cons,List.prod_cons,mul_assoc]⟩

private theorem powValue {A R} [CommRing R] (ops : RingCode A) (one : A) (read : A→R) (alg : ops.Correct read)
    (unit : read one=1) (x : A) (n : ℕ) : read (ops.power one x n)=(read x)^n := by
  induction n with
  | zero => simpa [RingCode.power] using unit
  | succ n ih => rw [RingCode.power,alg.2.2.2,ih,pow_succ]

private theorem folded {A R} [CommRing R] (ops : RingCode A) (one : A) (bits : List Bool) (read : A→R) (alg : ops.Correct read)
    (unit : read one=1) (xs : List (ℕ×PortForm A)) :
    read (xs.foldr (fun p y=>ops.mul (ops.power one (ops.formAt bits p.2) p.1) y) one)=(xs.map (weight ops read bits)).prod := by
  induction xs with
  | nil => simpa using unit
  | cons x xs ih => rw [List.foldr_cons,alg.2.2.2,powValue _ _ _ alg unit,ih,List.map_cons,List.prod_cons]; rfl

/-- Consume the length-prefixed list of source powers starting at the cursor returned by
the coefficient routine, and multiply their product into the packet coefficient. -/
theorem solution {v w : ℕ} {A R : Type} [CommRing R] (K : Kernel v)
    (params : Store v) (ops : RingCode A) (c : TapeCodec A) (one : A) (valid : Implements K params ops c.write)
    (fixed : ∀x,(c.write x).length=w) (read : A→R) (alg : ops.Correct read) (unit : read one=1) (inj : Function.Injective read)
    (bits rest : List Bool) (xs : List (ℕ×PortForm A)) (coefficient : A) (s : Store (v+32))
    (f : Frame (w:=w) K params ops c bits s) (raw : s (publicPort v 0)=((TapeCodec.natural.pair (TapeCodec.form c)).list).write xs++rest)
    (initial : s (publicPort v 20)=c.write coefficient) :
    let t := (SourceMachine.program K).proc.result s
    Frame (w:=w) K params ops c bits t ∧ t (publicPort v 0)=rest ∧ t (publicPort v 20)=
      c.write (ops.mul coefficient (xs.foldr (fun p y=>ops.mul (ops.power one (ops.formAt bits p.2) p.1) y) one)) := by
  let a := (words K (header 10)).proc.result s
  have input : s (publicPort v 0)=TapeCodec.natural.write xs.length++(xs.flatMap (sourceBytes c)++rest) := by
    have fields : sourceBytes c=(fun x=>TapeCodec.natural.write x.1++(TapeCodec.form c).write x.2) := rfl
    simpa only [TapeCodec.list,TapeCodec.pair,fields,List.append_assoc] using raw
  obtain ⟨frame,cursor,count,prev⟩ := parse K params ops c valid bits _ s f 10 (by decide) xs.length input
  obtain ⟨z,last,done_,result,product_⟩ := many K params ops c valid fixed read alg bits rest xs coefficient a frame cursor
    (prev.trans initial) ((congrArg List.length count).trans (by simp))
  refine ⟨last,done_,result.trans (congrArg c.write (inj ?_))⟩
  rw [product_,alg.2.2.2,folded _ _ _ _ alg unit]
