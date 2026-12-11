-- Prove2me | solution 1 for DynApproxIdx.Main.native_initialize_suspended_build_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:15:57.687044+00:00
-- url     : https://prove2.me/submissions/49998573-d701-442d-a8d7-b9feafdd2c36

import Definitions.hex_75.hex_8a.Def_DynApproxIdx_Main_NativeInitSuspendedFrame
import Theorems.hex_02.hex_b4.Thm_DynApproxIdx_Main_native_copy_catalog_references

open DynApproxIdx.Main DynApproxIdx.Main.NativeInitSuspendedFrame DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

theorem solution : NativeInitSuspendedFrame.Spec := by
  constructor
  · intro R src f words s valid
    obtain ⟨srcFloor,frameFloor,srcFit,frameFit⟩:=valid.range
    obtain ⟨srcAt,frameAt⟩:=valid.fields
    obtain ⟨len,source,fit⟩:=valid.data
    have H := valid.separation
    let a:=s.put 9 128
    let b:=a.put 60 (f+1)
    have step1 : BEval R (.set 9 128) s 1 a := .set (by change 128<R;omega)
    have aFrame : a.mem 63=f := (updateAway _ _ _ _ (by decide)).trans frameAt
    have step2 : BEval R (.set 60 (reg 63+1)) a 1 b := by
      change BEval _ _ _ _ (a.put 60 (f+1))
      rw [←show (reg 63+1 : Expr).eval a.mem=f+1 by change a.mem 63+1=f+1;rw [aFrame]]
      exact .set ⟨⟨.inl (by decide),aFrame.symm ▸ (by omega : f<R)⟩,by change 1<R;omega⟩
    have keptB (i : ℕ) (h₁ : i≠9) (h₂ : i≠60) : b.mem i=s.mem i :=
      (updateAway _ _ _ _ h₂).trans (updateAway _ _ _ _ h₁)
    have pcB : b.mem 63=f := (keptB _ (by decide) (by decide)).trans frameAt
    have readyWords : wordsAt b.mem src words := by
      intro i hi
      exact (keptB _ (by omega) (by omega)).trans (source i hi)
    obtain ⟨c,copy,virtual,raw,_,ci,co,keptC⟩:=native_copy_catalog_references.1 R src (f+1) words b
      srcFloor (by omega) (by omega) (by omega) (by omega)
      ((keptB _ (by decide) (by decide)).trans srcAt)
      ((updateAway _ _ _ _ (by decide)).trans ((updateAt _ _ _).trans len.symm)) (updateAt _ _ _) readyWords fit
    have pcC : c.mem 63=f := (keptC _ (by decide) (.inl (by omega))).trans pcB
    let d:=c.put f 0
    have step3 : BEval R reset c 1 d := by
      change BEval R (.store (reg 63) 0) c 1 (c.put f 0)
      rw [←show (reg 63).eval c.mem=f from pcC]
      exact .store ⟨.inl (by decide),pcC.symm ▸ (by omega : f<R)⟩ (.inr (by change 128 ≤ c.mem 63;omega))
        (by change 0<R;omega)
    have eval : BEval R program s 389 d := by
      rw [len] at copy
      exact .seq (.seq step1 step2) (.seq copy step3)
    refine ⟨d,eval,updateAt _ _ _,(updateAway _ _ _ _ (by omega)).trans pcC,?_,?_,ci,co,?_⟩
    · intro i hi
      exact (updateAway _ _ _ _ (by omega)).trans (virtual i hi)
    · intro i hi
      exact (updateAway _ _ _ _ (by omega)).trans (raw i hi)
    · intro i miss sep
      simp only [regs,List.mem_cons,List.mem_nil_iff,or_false,not_or] at miss
      exact (updateAway _ _ _ _ (by omega)).trans ((keptC _ miss.2.2 (by omega)).trans (keptB _ miss.1 miss.2.1))
  · refine ⟨?_,native_copy_catalog_references.2,?_⟩
    · dsimp [arguments,Cmd.room,Expr.need];decide
    · dsimp [reset,Cmd.room,Expr.need];decide
