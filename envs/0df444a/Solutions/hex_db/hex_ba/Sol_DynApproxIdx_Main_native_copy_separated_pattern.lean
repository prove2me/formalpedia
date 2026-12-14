-- Prove2me | solution 1 for DynApproxIdx.Main.native_copy_separated_pattern
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:56:41.837531+00:00
-- url     : https://prove2.me/submissions/29e9414f-37b9-4059-b329-ba0843c88401

import Definitions.hex_4a.hex_c4.Def_DynApproxIdx_Main_NativeCopySeparatedPattern
import Theorems.hex_02.hex_b4.Thm_DynApproxIdx_Main_native_copy_catalog_references
import Theorems.hex_29.hex_6d.Thm_DynApproxIdx_Main_native_save_and_restore_fixed_scale_query_header

open DynApproxIdx.Main DynApproxIdx.Main.NativeCopySeparatedPattern DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRawHeaderSwap (base)
open DynApproxIdx.Main.FixedScaleQueryArena (limit)
open DynApproxIdx.Main.NativeBindQueryIngress (raw)
open DynApproxIdx.Main.FixedScaleController (header)
open DynApproxIdx.Main.NativeQueryInputHeader (lengthCell tagCell)
set_option maxHeartbeats 1300000
private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem putReg {R r v : ℕ} {s : NatState} {e : Expr}
    (small : e.small R s.mem) (val : e.eval s.mem=v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←val];exact .set small

theorem solution : NativeCopySeparatedPattern.Spec := by
  constructor
  · intro R U H dst n k tag pat s ready
    obtain ⟨floor,before,room⟩:=ready.range
    obtain ⟨stateH,stateU,stateD⟩:=ready.layout
    have large : 9*U ≤ limit U H := by unfold limit;omega
    have countH : H ≤ limit U H := by
      have h : H ≤ (96+2*H)*U := (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
      unfold limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
      omega
    have formula : limit U H=(113+2*H)*U := by
      unfold limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
      ring
    have rawEq : raw U H=75*limit U H:=rfl
    have qLo : 161 ≤ raw U H := by omega
    have smallH : height.small R s.mem :=
      ⟨by change 133<R;omega,.inr (by change 128 ≤ 133;decide),stateH.symm ▸ (by omega : H<R)⟩
    have whereU : (161+5*height : Expr).eval s.mem=base H+1 := by
      change 161+5*s.mem (header+5)=160+5*H+1
      rw [stateH];omega
    have saved : savedArena.eval s.mem=U := by
      change s.mem ((161+5*height : Expr).eval s.mem)=U
      rw [whereU,stateU]
    have smallU : savedArena.small R s.mem := by
      refine ⟨⟨by change 161<R;omega,by change 5<R ∧ _;exact ⟨by omega,smallH⟩⟩,?_,?_⟩
      · rw [whereU];exact .inr (by change 128 ≤ 160+5*H+1;omega)
      · change savedArena.eval s.mem<R
        rw [saved];omega
    let a:=s.put 8 (raw U H)
    let b:=a.put 9 pat.length
    let c:=b.put 60 dst
    have plan1 : BEval R (.set 8 source) s 1 a :=
      putReg ⟨by change 75<R;omega,⟨by change 113<R;omega,by change 2<R ∧ _;exact ⟨by omega,smallH⟩⟩,smallU⟩
        (by change 75*((113+2*s.mem (header+5))*savedArena.eval s.mem)=raw U H;rw [stateH,saved,rawEq,formula])
    have patA : a.mem lengthCell=pat.length :=
      (updateAway _ _ _ _ (by decide)).trans ready.fields.2.2.1
    have plan2 : BEval R (.set 9 count) a 1 b := putReg
      ⟨by change 155<R;omega,.inr (by change 128 ≤ 155;decide),patA.symm ▸ (by omega : pat.length<R)⟩ patA
    have keepB (i : ℕ) (h₁ : i≠8) (h₂ : i≠9) : b.mem i=s.mem i :=
      (updateAway _ _ _ _ h₂).trans (updateAway _ _ _ _ h₁)
    have dstB : b.mem 141=dst := (keepB _ (by decide) (by decide)).trans stateD
    have plan3 : BEval R (.set 60 target) b 1 c := putReg
      ⟨by change 141<R;omega,.inr (by change 128 ≤ 141;decide),dstB.symm ▸ (by omega : dst<R)⟩ dstB
    have memory (i : ℕ) (lo : 128 ≤ i) : c.mem i=s.mem i :=
      (updateAway _ _ _ _ (by omega)).trans (keepB _ (by omega) (by omega))
    have unchanged : NativeNumericFormation.wordsAt c.mem (raw U H) pat := by
      intro i hi
      exact (memory _ (by omega)).trans (ready.rawWords i hi)
    have p8 : c.mem 8=raw U H :=
      (updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _))
    have p9 : c.mem 9=pat.length := (updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _)
    obtain ⟨d,work,copied,_,_,di,doo,after⟩:=native_copy_catalog_references.1 R (raw U H) dst pat c
      (by omega) (by omega) (by omega) room (.inl before) p8 p9 (updateAt _ _ _) unchanged ready.fits.2.2.2
    have old (j : ℕ) (lo : 128 ≤ j) (hi : j < dst) : d.mem j=s.mem j :=
      (after j (by omega) (.inl hi)).trans (memory _ lo)
    obtain ⟨e,restore,mAt,tagAt,nAt,kAt,ei,eo,steady⟩:=native_save_and_restore_fixed_scale_query_header.2.1
      R pat.length tag n k d (by omega) (by omega) ready.fits.2.2.1 ready.fits.1 ready.fits.2.1
      ((old 155 (by decide) (by omega)).trans ready.fields.2.2.1)
      ((old 156 (by decide) (by omega)).trans ready.fields.2.2.2)
      ((old 131 (by decide) (by omega)).trans ready.fields.2.1)
      ((old 128 (by decide) (by omega)).trans ready.fields.1)
    have bindEval : BEval R NativeCopySeparatedPattern.bind s 3 c := .seq plan1 (.seq plan2 plan3)
    refine ⟨e,?_,?_,mAt,tagAt,nAt,kAt,ei.trans di,eo.trans doo,?_⟩
    · rw [show 3*pat.length+9=3+((3*pat.length+2)+4) by omega]
      exact .seq bindEval (.seq work restore)
    · intro i hi
      exact (steady _ (by simp;omega)).trans (copied i hi)
    · intro j lo apart
      exact (steady _ (by simp;omega)).trans ((after _ (by omega) apart).trans (memory _ lo))
  · refine ⟨?_,native_copy_catalog_references.2,native_save_and_restore_fixed_scale_query_header.2.2.2⟩
    dsimp [NativeCopySeparatedPattern.bind,source,target,count,savedArena,height,Cmd.room,Expr.need]
    decide
