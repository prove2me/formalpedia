-- Prove2me | solution 1 for DynApproxIdx.Main.native_seal_fixed_scale_parse_edit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:04:10.702191+00:00
-- url     : https://prove2.me/submissions/d685662c-0cf4-427d-a027-f31de66cd3fc

import Definitions.hex_3d.hex_72.Def_DynApproxIdx_Main_NativeSealParseEdit
import Theorems.hex_87.hex_1f.Thm_DynApproxIdx_Main_native_publish_terminal_parse_and_record_rejection
import Theorems.hex_5e.hex_5c.Thm_DynApproxIdx_Main_native_enter_rejected_fixed_scale_mode

open DynApproxIdx.Main DynApproxIdx.Main.NativeSealParseEdit DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (header directory)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativePublishTerminalParse (terminal codeOf)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

theorem solution : NativeSealParseEdit.Spec := by
  constructor
  · intro R start source U inv root n before removed added after s ready
    obtain ⟨sourceFit,nFit,rootFit⟩:=ready.room
    obtain ⟨baseRoot,sizeWord,inverse,scale⟩:=ready.original
    have cap : 160<R := by change 161<R at sourceFit;omega
    obtain ⟨a,u,aBound,parseCode,pop,flag,term,ui,uo,heapU⟩:=
      native_publish_terminal_parse_and_record_rejection.1 R start source before removed added after s ready.parse
    let v:=u.put textCount n
    have keep (j : ℕ) (no : j≠textCount) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne no]
    have leftCount : u.mem sourceCount=n := (heapU _ (by decide)).trans sizeWord
    have len : BEval R lengthCommit u 1 v := by
      change BEval R (.store (.lit textCount) (.load (.lit sourceCount))) u 1 (u.put textCount n)
      rw [←leftCount]
      exact .store (by change 131<R;omega) (Or.inr (by change 128 ≤ textCount;decide))
        ⟨sourceFit,Or.inr (by change 128 ≤ sourceCount;decide),leftCount.symm ▸ nFit⟩
    have text := show v.mem textCount=n by simp [v,NatState.put]
    have popV := (keep 38 (by decide)).trans pop
    have flagV := (keep flagCell (by decide)).trans flag
    have termV (h : after.length≤1) : v.mem terminal=codeOf after := (keep terminal (by decide)).trans (term h)
    have bound : after.length<R := by
      have b := ready.parse.fits.2.2.2.2.1
      have o := ready.parse.size
      obtain ⟨l,r,_,old,new⟩:=ready.parse.splice
      rw [old] at o
      rw [new]
      simp at o ⊢
      omega
    have guard : (1 : Expr).small R v.mem ∧ (reg 38).small R v.mem :=
      ⟨by change 1<R;omega,Or.inl (by decide),popV.symm ▸ bound⟩
    have basic (j : ℕ) (low : 128 ≤ j) (no : j∉([flagCell,terminal,textCount] : List ℕ)) : v.mem j=s.mem j := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at no
      exact (keep _ no.2.2).trans (heapU _ (by simpa only [List.mem_cons,not_or] using
        (show j≠38 ∧ j≠39 ∧ j≠40 ∧ j∉([flagCell,terminal] : List ℕ) from
          ⟨by omega,by omega,by omega,by simp [no.1,no.2.1]⟩)))
    by_cases rejected : 1<after.length
    · have input : NativeEnterRejectedMode.Input R U inv root v :=
        ⟨(keep _ (by decide)).trans ((heapU _ (by decide)).trans scale),
          (keep _ (by decide)).trans ((heapU _ (by decide)).trans inverse),
          (keep _ (by decide)).trans ((heapU _ (by decide)).trans baseRoot),
          by simpa [rejected] using flagV,ready.scale,ready.areas,rootFit⟩
      obtain ⟨d,installed,config,stays,di,doo,heapD⟩:=native_enter_rejected_fixed_scale_mode.1 R U inv root v input
      have accept : (1 : Expr).eval v.mem < (reg 38).eval v.mem := by change 1 < v.mem 38;omega
      refine ⟨a+(1+18),d,by omega,.seq parseCode (.seq len (.yes guard accept installed)),
        (heapD _ (by decide) (Or.inl (by decide))).trans text,by simpa [rejected] using stays,
        fun impossible=>by omega,fun _=>config,di.trans ui,doo.trans uo,?_⟩
      intro j low no apart
      exact (heapD _ low (apart.resolve_left (by omega))).trans (basic _ low no)
    · have accept : (reg 38).eval v.mem ≤ (1 : Expr).eval v.mem := by change v.mem 38≤1;omega
      exact ⟨a+(1+1),v,by omega,.seq parseCode (.seq len (.no guard accept (.skip _))),
        text,flagV,termV,fun impossible=>False.elim (rejected impossible),ui,uo,fun j lo no _=>basic j lo no⟩
  · exact ⟨native_publish_terminal_parse_and_record_rejection.2,by dsimp [lengthCommit,Cmd.room,Expr.need];decide,
      ⟨by dsimp [Expr.need];decide,native_enter_rejected_fixed_scale_mode.2,trivial⟩⟩
