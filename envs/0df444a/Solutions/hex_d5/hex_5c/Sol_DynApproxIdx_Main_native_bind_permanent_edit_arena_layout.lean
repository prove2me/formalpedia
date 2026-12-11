-- Prove2me | solution 1 for DynApproxIdx.Main.native_bind_permanent_edit_arena_layout
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:04:13.721262+00:00
-- url     : https://prove2.me/submissions/7018ef6d-d61d-47b9-b658-bfb9b0d453a6

import Definitions.hex_48.hex_84.Def_DynApproxIdx_Main_NativePermanentEditLayout

open DynApproxIdx.Main DynApproxIdx.Main.NativePermanentEditLayout DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (header setAll)
open DynApproxIdx.Main.NativeLetterIngress (Edit)
set_option maxHeartbeats 1500000

private abbrev Assignment := ℕ×Expr×ℕ
private def evaluate (seq : List Assignment) (s : NatState) : NatState :=
  seq.foldl (fun u x=>u.put x.1 x.2.2) s
private def verified (R : ℕ) : List Assignment→NatState→Prop
  | [],_ => True
  | (r,e,v)::xs,s => e.eval s.mem=v ∧ e.small R s.mem ∧ verified R xs (s.put r v)
private theorem exec {R} (xs : List Assignment) (s : NatState) (ok : verified R xs s) :
    BEval R (setAll (xs.map (fun x=>(x.1,x.2.1)))) s xs.length (evaluate xs s) := by
  induction xs generalizing s with
  | nil => exact .skip _
  | cons x xs ih =>
    obtain ⟨eq,small,tail⟩:=ok
    have fst : BEval R (.set x.1 x.2.1) s 1 (s.put x.1 x.2.2) := by rw [←eq];exact .set small
    change BEval R (.seq (.set x.1 x.2.1) (setAll (xs.map (fun x=>(x.1,x.2.1))))) s (xs.length+1) (evaluate xs (s.put x.1 x.2.2))
    rw [Nat.add_comm]
    exact .seq fst (ih _ tail)
private theorem keep (u : NatState) (p v j : ℕ) (off : j≠p) : (u.put p v).mem j=u.mem j := by
  simp [NatState.put,Function.update_of_ne off]
private theorem unassigned {j} (xs : List Assignment) (s : NatState) (no : j∉xs.map Prod.fst) :
    (evaluate xs s).mem j=s.mem j := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have h : j≠x.1 ∧ j∉xs.map Prod.fst := by simpa only [List.map_cons,List.mem_cons,not_or] using no
    change (evaluate xs (s.put x.1 x.2.2)).mem j=s.mem j
    rw [ih _ h.2,keep _ _ _ _ h.1]

def measures (U H : ℕ) : List Assignment :=
  [(40,.load (.lit (header+7)),U),(41,.load (.lit (header+5)),H),(42,(96+2*reg 41)*reg 40,start U H)]
def bindPointers (U H : ℕ) : List Assignment :=
  [(47,68*reg 40,DualPatchFringes.widths U),(48,reg 42+8*reg 40,inverse U H),(59,reg 42+2*reg 40,retained U H)]

theorem solution : NativePermanentEditLayout.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro R U H e s large capacity memU memH kind
    have startGe : 96*U ≤ start U H := by unfold start;exact Nat.mul_le_mul_right _ (by omega)
    have heightGe : H ≤ start U H := by
      unfold start
      exact (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
    have startFit : start U H < R := by unfold inverse at capacity;omega
    have uFit : U < R := by omega
    have hFit : H < R := by omega
    have big : 159 < R := by omega
    let u:=evaluate (measures U H) s
    let v:=evaluate (bindPointers U H) u
    have measureFit : verified R (measures U H) s := by
      change s.mem 135=U at memU
      change s.mem 133=H at memH
      simp only [measures,verified,Expr.eval,Expr.small,Op.nat,NatState.put,
        show header+7=135 from rfl,show header+5=133 from rfl,start,memU,memH]
      norm_num [Outside] at *
      omega
    have measured : BEval R (setAll measurements) s 3 u := exec _ _ measureFit
    have mem40 : u.mem 40=U := by simp [u,evaluate,measures,NatState.put,Function.update_of_ne,memU]
    have mem42 : u.mem 42=start U H := by
      simp [u,evaluate,measures,NatState.put,Function.update_of_ne,memU,memH,Expr.eval,Op.nat,start]
    have bindFit : verified R (bindPointers U H) u := by
      simp only [bindPointers,verified,Expr.eval,Expr.small,Op.nat,NatState.put,
        DualPatchFringes.widths,inverse,retained,mem40,mem42]
      norm_num [Outside] at *
      omega
    have pointersRun : BEval R (setAll pointers) u 3 v := exec _ _ bindFit
    have v40 : v.mem 40=U := by simp [v,evaluate,bindPointers,NatState.put,Function.update_of_ne,mem40]
    have v42 : v.mem 42=start U H := by simp [v,evaluate,bindPointers,NatState.put,Function.update_of_ne,mem42]
    have v47 : v.mem 47=DualPatchFringes.widths U := by simp [v,evaluate,bindPointers,NatState.put,Expr.eval,Op.nat,mem40,mem42,DualPatchFringes.widths]
    have v48 : v.mem 48=inverse U H := by simp [v,evaluate,bindPointers,NatState.put,Expr.eval,Op.nat,mem40,mem42,inverse]
    have v59 : v.mem 59=retained U H := by simp [v,evaluate,bindPointers,NatState.put,Expr.eval,Op.nat,mem40,mem42,retained]
    have mainRegs (j : ℕ) (no : j∉registers) : v.mem j=s.mem j := by
      exact (unassigned _ _ (by simp [bindPointers,registers] at *;tauto)).trans
        (unassigned _ _ (by simp [measures,registers] at *;tauto))
    let x:=v.put DualPatchFringes.oldMiddle (oldMid U H)
    let y:=x.put DualPatchFringes.newMiddle (newMid U H)
    let z:=y.put NativeAdvanceEditPatchHeader.patchBase (patches U H)
    have first : BEval R (.store (.lit DualPatchFringes.oldMiddle) (reg 42+3)) v 1 x := by
      have eq : (reg 42+3 : Expr).eval v.mem=oldMid U H := by change v.mem 42+3=_;rw [v42];rfl
      change BEval R _ v 1 (v.put DualPatchFringes.oldMiddle (oldMid U H))
      rw [←eq]
      exact .store (by change 149 < R;omega) (Or.inr (by change 128 ≤ 149;decide))
        ⟨⟨Or.inl (by decide),v42.symm ▸ startFit⟩,by change 3 < R;omega⟩
    have x40 : x.mem 40=U := (keep _ _ _ _ (by decide)).trans v40
    have x42 : x.mem 42=start U H := (keep _ _ _ _ (by decide)).trans v42
    have second : BEval R (.store (.lit DualPatchFringes.newMiddle) (reg 42+reg 40+3)) x 1 y := by
      have eq : (reg 42+reg 40+3 : Expr).eval x.mem=newMid U H := by change x.mem 42+x.mem 40+3=_;rw [x42,x40];rfl
      change BEval R _ x 1 (x.put DualPatchFringes.newMiddle (newMid U H))
      rw [←eq]
      exact .store (by change 150 < R;omega) (Or.inr (by change 128 ≤ 150;decide))
        ⟨⟨⟨Or.inl (by decide),x42.symm ▸ startFit⟩,Or.inl (by decide),x40.symm ▸ uFit⟩,by change 3 < R;omega⟩
    have y40 : y.mem 40=U := (keep _ _ _ _ (by decide)).trans x40
    have y42 : y.mem 42=start U H := (keep _ _ _ _ (by decide)).trans x42
    have third : BEval R (.store (.lit NativeAdvanceEditPatchHeader.patchBase) (reg 42+3*reg 40)) y 1 z := by
      have eq : (reg 42+3*reg 40 : Expr).eval y.mem=patches U H := by change y.mem 42+3*y.mem 40=_;rw [y42,y40];rfl
      change BEval R _ y 1 (y.put NativeAdvanceEditPatchHeader.patchBase (patches U H))
      rw [←eq]
      exact .store (by change 159 < R;omega) (Or.inr (by change 128 ≤ 159;decide))
        ⟨⟨Or.inl (by decide),y42.symm ▸ startFit⟩,by change 3 < R;omega,Or.inl (by decide),y40.symm ▸ uFit⟩
    have controls : BEval R putHeader v 3 z := .seq first (.seq second (.seq third (.skip _)))
    have headerKeep (j : ℕ) (no : j∉headerWrites) : z.mem j=v.mem j := by
      have h : j≠DualPatchFringes.oldMiddle ∧ j≠DualPatchFringes.newMiddle ∧ j≠NativeAdvanceEditPatchHeader.patchBase :=
        by simpa [headerWrites] using no
      exact (keep _ _ _ _ h.2.2).trans ((keep _ _ _ _ h.2.1).trans (keep _ _ _ _ h.1))
    have tag : z.mem 4=e.tag := (headerKeep _ (by decide)).trans ((mainRegs _ (by decide)).trans kind)
    have z40 := (headerKeep 40 (by decide)).trans v40
    have z42 := (headerKeep 42 (by decide)).trans v42
    have bound : e.tag < R := by cases e <;> simp [Edit.tag] <;> omega
    have gate : (reg 4).small R z.mem ∧ (1 : Expr).small R z.mem :=
      ⟨⟨Or.inl (by decide),tag.symm ▸ bound⟩,by change 1 < R;omega⟩
    let middle:=NativeStartEditDirectory.middle e (oldMid U H) (newMid U H)
    let out:=z.put 58 middle
    have selected : BEval R NativePermanentEditLayout.select z 2 out := by
      cases e with
      | insertion c =>
        have yes : (reg 4).eval z.mem < (1 : Expr).eval z.mem := by change z.mem 4 < 1;rw [tag];change 0<1;decide
        have eq : (reg 42+reg 40+3 : Expr).eval z.mem=middle := by change z.mem 42+z.mem 40+3=_;rw [z42,z40];rfl
        have assign : BEval R (.set 58 (reg 42+reg 40+3)) z 1 out := by
          change BEval R _ z 1 (z.put 58 middle)
          rw [←eq]
          exact .set ⟨⟨⟨Or.inl (by decide),z42.symm ▸ startFit⟩,Or.inl (by decide),z40.symm ▸ uFit⟩,by change 3 < R;omega⟩
        exact .yes gate yes assign
      | deletion =>
        have no : (1 : Expr).eval z.mem≤(reg 4).eval z.mem := by change 1 ≤ z.mem 4;rw [tag];decide
        have eq : (reg 42+3 : Expr).eval z.mem=middle := by change z.mem 42+3=_;rw [z42];rfl
        have assign : BEval R (.set 58 (reg 42+3)) z 1 out := by
          change BEval R _ z 1 (z.put 58 middle)
          rw [←eq]
          exact .set ⟨⟨Or.inl (by decide),z42.symm ▸ startFit⟩,by change 3 < R;omega⟩
        exact .no gate no assign
    have image : Image U H e out := by
      refine ⟨(keep _ _ _ _ (by decide)).trans ((headerKeep _ (by decide)).trans v47),
        (keep _ _ _ _ (by decide)).trans ((headerKeep _ (by decide)).trans v48),
        (keep _ _ _ _ (by decide)).trans ((headerKeep _ (by decide)).trans v59),by simp [out,middle,NatState.put],?_,?_,?_⟩
      all_goals simp [out,z,y,x,NatState.put,DualPatchFringes.oldMiddle,DualPatchFringes.newMiddle,NativeAdvanceEditPatchHeader.patchBase]
    refine ⟨out,.seq measured (.seq pointersRun (.seq controls selected)),image,rfl,rfl,?_⟩
    intro j guard no
    have avoid : j≠58 := by simp [registers] at guard;tauto
    exact (keep _ _ _ _ avoid).trans ((headerKeep _ no).trans (mainRegs _ guard))
  · dsimp [program,measurements,pointers,setAll,putHeader,cmds,NativePermanentEditLayout.select,Cmd.room,Expr.need]
    decide
  · intro U H large
    have first : 96*U ≤ start U H := by unfold start;exact Nat.mul_le_mul_right _ (by omega)
    have sides : (70+2*H)*U ≤ start U H := by unfold start;exact Nat.mul_le_mul_right _ (by omega)
    unfold DualPatchFringes.widths DualPatchFringes.scratch oldMid newMid retained patches inverse
    omega
