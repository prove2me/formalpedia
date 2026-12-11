-- Prove2me | solution 1 for DynApproxIdx.Main.native_transfer_query_side_plane_for_tree_build
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:55:11.524522+00:00
-- url     : https://prove2.me/submissions/f7b76f7b-d52a-4cce-87b2-fb4eeec4f18f

import Definitions.hex_a8.hex_47.Def_DynApproxIdx_Main_NativeBridgeQuerySidePlane
import Theorems.hex_f6.hex_66.Thm_DynApproxIdx_Main_native_scatter_emitted_name_plane
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeBridgeQuerySidePlane DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

theorem solution : NativeBridgeQuerySidePlane.Spec := by
  constructor
  · intro R f q src dst N copy ids words s trial
    obtain ⟨floor,fFit,qLow,srcLow,dstLow,qFit,srcFit,dstFit⟩:=trial.room
    obtain ⟨fAt,dstAt,srcAt,qAt,eAt⟩:=trial.fields
    obtain ⟨a,step1,a14,af,ai,ao,heapA⟩:=native_save_and_restore_errata_call_frame.2.1
      R f 0 [14] [dst] s floor (by simp;omega) fAt rfl (by decide) (by decide)
      (by intro i hi;simp at hi;subst i;omega)
      (by
        intro i hi
        have h : i=0 := by simpa using hi
        subst i
        exact dstAt)
    have sourceA : a.mem (f+15)=src := (heapA _ (by simp <;> omega)).trans srcAt
    obtain ⟨b,step2,b13,bf,bi,bo,heapB⟩:=native_save_and_restore_errata_call_frame.2.1
      R f 15 [13] [src] a floor (by simp;omega) af rfl (by decide) (by decide)
      (by intro i hi;simp at hi;subst i;omega)
      (by
        intro i hi
        have h : i=0 := by simpa using hi
        subst i
        exact sourceA)
    have eB : b.mem 59=q+6*ids.length := (heapB _ (by decide)).trans ((heapA _ (by decide)).trans eAt)
    have qB : b.mem 61=q := (heapB _ (by decide)).trans ((heapA _ (by decide)).trans qAt)
    let c:=b.put 60 (q+6*ids.length)
    let u:=c.put 59 q
    have eStep : BEval R (.set 60 (reg 59)) b 1 c := by
      change BEval _ _ _ _ (b.put 60 (q+6*ids.length))
      rw [←show (reg 59).eval b.mem=q+6*ids.length from eB]
      exact .set ⟨.inl (by decide),eB.symm ▸ qFit⟩
    have qC : c.mem 61=q := (updateAway _ _ _ _ (by decide)).trans qB
    have qStep : BEval R (.set 59 (reg 61)) c 1 u := by
      have qSmall : q<R := by omega
      change BEval _ _ _ _ (c.put 59 q)
      rw [←show (reg 61).eval c.mem=q from qC]
      exact .set ⟨.inl (by decide),qC.symm ▸ qSmall⟩
    have back (i : ℕ) (off₆₀ : i≠60) (off₅₉ : i≠59) : u.mem i=b.mem i :=
      (updateAway _ _ _ _ off₅₉).trans (updateAway _ _ _ _ off₆₀)
    have high (i : ℕ) (low : 128 ≤ i) : u.mem i=s.mem i :=
      (back _ (by omega) (by omega)).trans ((heapB _ (by simp;omega)).trans (heapA _ (by simp;omega)))
    have scatter : NativeScatterNamedPlane.Input R q src dst N copy ids words u := by
      refine ⟨⟨qLow,srcLow,dstLow,qFit,srcFit,dstFit⟩,trial.separation,
        ⟨(back _ (by decide) (by decide)).trans (b13 0 13 src rfl rfl),
          (back _ (by decide) (by decide)).trans ((heapB _ (by decide)).trans (a14 0 14 dst rfl rfl)),
          updateAt _ _ _,(updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _)⟩,?_,?_⟩
      · intro i hi
        rw [high _ (by omega)]
        exact trial.packet i hi
      · intro i hi
        obtain ⟨bound,fit,readAt⟩:=trial.bits i hi
        rw [←high (src+i) (by omega)] at readAt
        exact ⟨bound,fit,readAt⟩
    obtain ⟨d,work,eD,bits,dI,dO,keep⟩:=native_scatter_emitted_name_plane.1 R q src dst N copy ids words u scatter
    have init : BEval R bind s 4 u := .seq step1 (.seq step2 (.seq eStep qStep))
    have full : BEval R (program copy) s (5*ids.length+5) d := by
      rw [show 5*ids.length+5=4+(5*ids.length+1) by omega]
      exact .seq init work
    have dstLo (i : ℕ) (below : i < 128) : ∀id∈ids,i≠dst+id := fun _ _=>by omega
    refine ⟨d,full,eD,(keep _ (by decide) (dstLo _ (by decide))).trans
      ((updateAway _ _ _ _ (by decide)).trans qC),
      (keep _ (by decide) (dstLo _ (by decide))).trans ((back _ (by decide) (by decide)).trans bf),
      bits,dI.trans (bi.trans ai),dO.trans (bo.trans ao),?_⟩
    intro i miss sep
    simp only [regs,List.mem_cons,List.mem_nil_iff,or_false,not_or] at miss
    obtain ⟨a,b,c,e,g,h⟩:=miss
    exact (keep i (by simp [c,e,g]) sep).trans ((back i h g).trans ((heapB _ (by simp [a])).trans (heapA _ (by simp [b]))))
  · intro copy
    refine ⟨?_,native_scatter_emitted_name_plane.2 copy⟩
    dsimp [NativeBridgeQuerySidePlane.bind,NativeErrataCallFrame.restore,NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
