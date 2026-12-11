-- Prove2me | solution 1 for DynApproxIdx.Main.native_scatter_emitted_name_plane
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:54:09.870629+00:00
-- url     : https://prove2.me/submissions/8f97815e-49cc-474f-a46e-7570bb2d3d44

import Definitions.hex_6c.hex_35.Def_DynApproxIdx_Main_NativeScatterNamedPlane

open DynApproxIdx.Main DynApproxIdx.Main.NativeScatterNamedPlane DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩
private theorem putReg {R r v : ℕ} {s : NatState} {e : Expr}
    (small : e.small R s.mem) (val : e.eval s.mem=v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←val];exact .set small

theorem solution : NativeScatterNamedPlane.Spec := by
  constructor
  · intro R a src dst N copy ids
    induction ids generalizing a with
    | nil =>
      intro words s ok
      obtain ⟨aLo,srcLo,dstLo,aFit,srcFit,dstFit⟩:=ok.region
      obtain ⟨_,_,at59,at60⟩:=ok.fields
      have guard : (reg 59).small R s.mem ∧ (reg 60).small R s.mem :=
        ⟨onReg (by decide) (by simpa using aFit) at59,onReg (by decide) aFit at60⟩
      have no : (reg 60).eval s.mem ≤ (reg 59).eval s.mem := by change s.mem 60 ≤ s.mem 59;simpa [at59,at60]
      exact ⟨s,.stop guard no,by simpa using at59,by simp,rfl,rfl,fun _ _ _=>rfl⟩
    | cons id ids ih =>
      intro words s ok
      obtain ⟨aLo,srcLo,dstLo,aFit,srcFit,dstFit⟩:=ok.region
      obtain ⟨srcAt,dstAt,at59,at60⟩:=ok.fields
      obtain ⟨idFits,widthFits,readSource⟩:=ok.source id (by simp)
      have inBounds (k : ℕ) (hk : k<6*(ids.length+1)) : a+k < R := by simp at aFit;omega
      have at0 := ok.data 0 (by simp)
      change s.mem (a+5)=id at at0
      have idAddr : (reg 59+5 : Expr).eval s.mem=a+5 := by change s.mem 59+5=a+5;rw [at59]
      have idSmall : idWord.small R s.mem := by
        refine ⟨⟨onReg (by decide) (by omega) at59,by change 5<R;omega⟩,?_,?_⟩
        · rw [idAddr];exact .inr (by omega)
        · change s.mem ((reg 59+5 : Expr).eval s.mem)<R
          rw [idAddr,at0]
          omega
      have idValue : idWord.eval s.mem=id := by
        change s.mem ((reg 59+5 : Expr).eval s.mem)=id
        rw [idAddr,at0]
      let x:=s.put 55 id
      have x13 : x.mem 13=src := (updateAway _ _ _ _ (by decide)).trans srcAt
      have x55 : x.mem 55=id := updateAt _ _ _
      have valueReady : (value copy).small R x.mem ∧ (value copy).eval x.mem=words id := by
        cases copy with
        | false =>
          have z : words id=0 := readSource
          exact ⟨by change 0<R;omega,z.symm⟩
        | true =>
          have val : x.mem (src+id)=words id := (updateAway _ _ _ _ (by omega)).trans readSource
          have addr : (reg 13+reg 55 : Expr).eval x.mem=src+id := by change x.mem 13+x.mem 55=_;rw [x13,x55]
          refine ⟨⟨⟨onReg (by decide) (by omega) x13,onReg (by decide) (by omega) x55⟩,?_,?_⟩,?_⟩
          · rw [addr];exact .inr (by omega)
          · change x.mem ((reg 13+reg 55 : Expr).eval x.mem)<R
            rw [addr,val];exact widthFits
          · change x.mem ((reg 13+reg 55 : Expr).eval x.mem)=_
            rw [addr,val]
      let y:=x.put 15 (words id)
      have y14 : y.mem 14=dst :=
        (updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by decide)).trans dstAt)
      have y55 : y.mem 55=id := (updateAway _ _ _ _ (by decide)).trans x55
      have y15 : y.mem 15=words id := updateAt _ _ _
      have addr : target.eval y.mem=dst+id := by change y.mem 14+y.mem 55=_;rw [y14,y55]
      let z:=y.put (dst+id) (words id)
      have storeExec : BEval R store y 1 z := by
        change BEval _ (.store target (reg 15)) y 1 (y.put (dst+id) (words id))
        rw [←addr,←y15]
        refine .store ⟨onReg (by decide) (by omega) y14,onReg (by decide) (by omega) y55⟩ ?_
          (onReg (by decide) widthFits y15)
        rw [addr];exact .inr (by omega)
      have z59 : z.mem 59=a := (updateAway _ _ _ _ (by omega)).trans
        ((updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by decide)).trans at59))
      let u:=z.put 59 (a+6)
      have incrExec : BEval R (.set 59 (reg 59+6)) z 1 u :=
        putReg ⟨onReg (by decide) (by omega) z59,by change 6<R;omega⟩ (by change z.mem 59+6=a+6;rw [z59])
      have headExec : BEval R (step copy) s 4 u :=
        .seq (putReg idSmall idValue) (.seq (putReg valueReady.1 valueReady.2) (.seq storeExec incrExec))
      have keepHead (i : ℕ) (a₁ : i≠15) (a₂ : i≠55) (a₃ : i≠59) (a₄ : i≠dst+id) : u.mem i=s.mem i :=
        (updateAway _ _ _ _ a₃).trans ((updateAway _ _ _ _ a₄).trans
          ((updateAway _ _ _ _ a₁).trans (updateAway _ _ _ _ a₂)))
      have headAt : u.mem (dst+id)=words id :=
        (updateAway _ _ _ _ (by omega)).trans (updateAt _ _ _)
      have frameEnd : a+6+6*ids.length=a+6*(ids.length+1) := by omega
      have next : Input R (a+6) src dst N copy ids words u := by
        refine ⟨⟨by omega,srcLo,dstLo,by simpa [frameEnd] using aFit,srcFit,dstFit⟩,⟨?_,ok.apart.2⟩,
          ⟨(keepHead 13 (by decide) (by decide) (by decide) (by omega)).trans srcAt,
            (keepHead 14 (by decide) (by decide) (by decide) (by omega)).trans dstAt,updateAt _ _ _,
            (keepHead 60 (by decide) (by decide) (by decide) (by omega)).trans (by simpa [frameEnd] using at60)⟩,?_,?_⟩
        · have apart := ok.apart.1
          unfold NativePatchRelay.sep at apart ⊢
          simp only [List.length_cons] at apart
          omega
        · intro i hi
          have old := ok.data (i+1) (by simp;omega)
          have a₅ : a+6+6*i+5≠dst+id := by
            have apart := ok.apart.1
            unfold NativePatchRelay.sep at apart
            simp only [List.length_cons] at apart
            omega
          have eq : a+6+6*i+5=a+6*(i+1)+5 := by omega
          exact (keepHead _ (by omega) (by omega) (by omega) a₅).trans (by rw [eq];exact old)
        · intro i hi
          obtain ⟨bound,fit,readAt⟩:=ok.source i (List.mem_cons_of_mem _ hi)
          refine ⟨bound,fit,?_⟩
          cases copy
          · exact readAt
          · exact (keepHead _ (by omega) (by omega) (by omega) (by
              have region := ok.apart.2
              unfold NativePatchRelay.sep at region
              omega)).trans readAt
      obtain ⟨d,tailExec,d59,after,dIn,dOut,keepTail⟩:=ih (a+6) words u next
      have yes : (reg 59).eval s.mem < (reg 60).eval s.mem := by change s.mem 59<s.mem 60;simp [at59,at60]
      have fits : (reg 59).small R s.mem ∧ (reg 60).small R s.mem :=
        ⟨onReg (by decide) (by omega) at59,onReg (by decide) aFit at60⟩
      have result : BEval R (program copy) s (5*(id::ids).length+1) d := by
        have eval : BEval R (program copy) s (1+4+(5*ids.length+1)) d := .more fits yes headExec tailExec
        convert eval using 1 <;> simp <;> omega
      refine ⟨d,result,by simpa only [frameEnd,List.length_cons] using d59,?_,dIn,dOut,?_⟩
      · intro key here
        rcases List.mem_cons.mp here with equal|later
        · subst key
          by_cases used : id∈ids
          · exact after _ used
          · apply (keepTail (dst+id) (by simp;omega) ?_).trans headAt
            intro k inc eq
            have idsEqual : id=k := Nat.add_left_cancel eq
            subst k
            exact used inc
        · exact after _ later
      · intro i off apart
        simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at off
        exact (keepTail i (by simp [off.1,off.2.1,off.2.2])
          (fun k h=>apart k (List.mem_cons_of_mem _ h))).trans
            (keepHead _ off.1 off.2.1 off.2.2 (apart id (by simp)))
  · intro copy
    cases copy <;> dsimp [program,step,idWord,value,store,target,Cmd.room,Expr.need] <;> decide
