-- Prove2me | solution 1 for DynApproxIdx.Main.native_seal_query_parse_and_record_rejection
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:25:14.711016+00:00
-- url     : https://prove2.me/submissions/5c9eca4e-6bc6-48aa-98e7-8da7b5ac1205

import Definitions.hex_93.hex_ef.Def_DynApproxIdx_Main_NativeSealQueryParse
import Theorems.hex_29.hex_6d.Thm_DynApproxIdx_Main_native_save_and_restore_fixed_scale_query_header
import Theorems.hex_6f.hex_94.Thm_DynApproxIdx_Main_native_refresh_permanent_inverse_register
import Theorems.hex_5e.hex_5c.Thm_DynApproxIdx_Main_native_enter_rejected_fixed_scale_mode
import Theorems.hex_a3.hex_d6.Thm_DynApproxIdx_Main_native_record_sticky_sample_rejection

open DynApproxIdx.Main DynApproxIdx.Main.NativeSealQueryParse DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (header directory)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativePermanentEditLayout (inverse)

theorem solution : NativeSealQueryParse.Spec := by
  constructor
  · intro R U H root row pop m tag n k s input
    obtain ⟨floor,rowLow,rowFit,popFit,rootFit⟩:=input.room
    obtain ⟨mFit,tagFit,nFit,kFit⟩:=input.queries
    obtain ⟨height,scale,raw,clear⟩:=input.fields
    obtain ⟨rowAt,popAt⟩:=input.top
    obtain ⟨mAt,tagAt,nAt,kAt⟩:=input.saved
    let a:=s.put 38 pop
    have loadCount : BEval R count s 1 a := by
      have addr : (reg 62+1).eval s.mem=row+1 := by
        change s.mem 62+1=row+1
        rw [rowAt]
      have guard : (.load (reg 62+1) : Expr).small R s.mem := by
        refine ⟨⟨⟨.inl (by decide),?_⟩,by change 1<R;omega⟩,?_,?_⟩
        · rw [rowAt];omega
        · exact .inr (by rw [addr];omega)
        · rwa [addr,popAt]
      have read : (.load (reg 62+1) : Expr).eval s.mem=pop := by
        change s.mem ((reg 62+1).eval s.mem)=pop
        rw [addr,popAt]
      change BEval R (.set 38 (.load (reg 62+1))) s 1 (s.put 38 pop)
      rw [←read]
      exact .set guard
    have keepA (j : ℕ) (ne : j≠38) : a.mem j=s.mem j := by simp [a,NatState.put,Function.update_of_ne ne]
    have a38 : a.mem 38=pop := by simp [a,NatState.put]
    have af : a.mem flagCell=(if false then 1 else 0) := (keepA _ (by decide)).trans clear
    obtain ⟨cost,u,costBound,sticky,flag,ui,uo,heapU⟩:=native_record_sticky_sample_rejection.1
      R 38 pop false a (by decide) (by change 140 < R;omega) popFit a38 af
    have flagAt : u.mem flagCell=(if 1 < pop then 1 else 0) := by
      by_cases fail : 1 < pop <;> simpa [NativeStickyRejection.state,fail] using flag
    have u38 : u.mem 38=pop := (heapU _ (by decide)).trans a38
    have branch : (1 : Expr).small R u.mem ∧ (reg 38).small R u.mem :=
      ⟨by change 1<R;omega,.inl (by decide),u38.symm ▸ popFit⟩
    have keepU (j : ℕ) (ne : j≠flagCell) (ne38 : j≠38) : u.mem j=s.mem j :=
      (heapU j ne).trans (keepA j ne38)
    by_cases rejected : 1 < pop
    · let inv:=inverse U H
      let v:=u.put 48 inv
      have invFit : inv<R := by
        have h:=input.regions.2
        unfold NativeEnterRejectedMode.scratch at h
        change inverse U H<R
        omega
      have repair : BEval R NativeSealPermanentEdit.restoreInverse u 1 v :=
        native_refresh_permanent_inverse_register.1 R U H u floor input.scale invFit
          ((keepU _ (by decide) (by decide)).trans height) ((keepU _ (by decide) (by decide)).trans scale)
      have keepV (j : ℕ) (ne : j≠48) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne ne]
      have enter : NativeEnterRejectedMode.Input R U inv root v :=
        ⟨(keepV _ (by decide)).trans ((keepU _ (by decide) (by decide)).trans scale),
          by simp [v,NatState.put],
          (keepV _ (by decide)).trans ((keepU _ (by decide) (by decide)).trans raw),
          (keepV _ (by decide)).trans (by simpa [rejected] using flagAt),input.scale,input.regions,rootFit⟩
      obtain ⟨b,install,config,bFlag,bi,bo,heapB⟩:=native_enter_rejected_fixed_scale_mode.1 R U inv root v enter
      have keepB (j : ℕ) (lo : 128 ≤ j) (ne : j≠flagCell) (apart : j < base ∨ base+8 ≤ j) : b.mem j=s.mem j :=
        (heapB j lo apart).trans ((keepV _ (by omega)).trans (keepU _ ne (by omega)))
      obtain ⟨d,args,dm,dt,dn,dk,di,doo,heapD⟩:=native_save_and_restore_fixed_scale_query_header.2.1
        R m tag n k b floor mFit tagFit nFit kFit ((keepB _ (by decide) (by decide) (.inr (by decide))).trans mAt)
        ((keepB _ (by decide) (by decide) (.inr (by decide))).trans tagAt)
        ((keepB _ (by decide) (by decide) (.inl (by decide))).trans nAt)
        ((keepB _ (by decide) (by decide) (.inl (by decide))).trans kAt)
      have keepD (j : ℕ) (low : 128 ≤ j) : d.mem j=b.mem j := heapD j (by simp;omega)
      have yes : (1 : Expr).eval u.mem < (reg 38).eval u.mem := by change 1<u.mem 38;omega
      refine ⟨1+(cost+(1+(1+(17+4)))),d,by omega,.seq loadCount (.seq sticky (.yes branch yes
        (.seq repair (.seq install args)))),(keepD _ (by decide)).trans (by simpa [rejected] using bFlag),?_,
        fun impossible=>False.elim ((Nat.not_le_of_lt rejected) impossible),
        di.trans (bi.trans ui),doo.trans (bo.trans uo),?_⟩
      · intro _
        refine ⟨?_,dm,dt,dn,dk⟩
        intro j hj
        exact (keepD _ (by change 128 ≤ 141+j;omega)).trans (config j hj)
      · intro j low ne apart
        exact (keepD j low).trans (keepB j low ne (apart.resolve_left (by omega)))
    · have stay : (reg 38).eval u.mem ≤ (1 : Expr).eval u.mem := by change u.mem 38≤1;omega
      have same (j : ℕ) (ne38 : j≠38) : u.mem j=s.mem j := by
        by_cases isFlag : j=flagCell
        · subst j
          exact (by simpa [rejected] using flagAt : u.mem flagCell=0).trans clear.symm
        · exact keepU _ isFlag ne38
      exact ⟨1+(cost+1),u,by omega,.seq loadCount (.seq sticky (.no branch stay (.skip _))),
        flagAt,fun h=>False.elim (rejected h),fun _=>same,ui,uo,fun _ low _ _=>same _ (by omega)⟩
  · unfold program switchMode abandon
    exact ⟨by dsimp [count,Cmd.room,Expr.need];decide,native_record_sticky_sample_rejection.2.2 38 (by decide),
      ⟨by dsimp [Expr.need];decide,⟨native_refresh_permanent_inverse_register.2,native_enter_rejected_fixed_scale_mode.2,
        native_save_and_restore_fixed_scale_query_header.2.2.2⟩,trivial⟩⟩
