-- Prove2me | solution 1 for DynApproxIdx.Main.native_bind_and_refresh_fallback_edit_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:00:35.894042+00:00
-- url     : https://prove2.me/submissions/11663bfd-662a-4179-86ac-b8cb97fcc7dd

import Definitions.hex_fa.hex_b9.Def_DynApproxIdx_Main_NativeFallbackEditFrame
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeFallbackEditFrame DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleController (directory)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

theorem solution : NativeFallbackEditFrame.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R rb wb mid row s large small frame
    have big : base+4+[rb,wb,mid,row].length<R := by change 149<R;change 160<R at large;omega
    let u:=s.put 63 base
    have baseFit : base<R := by change 141<R;change 160<R at large;omega
    have put : BEval R (.set 63 (.lit base)) s 1 u := .set baseFit
    have up : u.mem 63=base := by simp [u,NatState.put]
    have same (j : ℕ) (h : j≠63) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne h]
    have uframe : wordsAt u.mem (base+4) [rb,wb,mid,row] := by
      intro i hi
      rw [same _ (by change 145+i≠63;omega)]
      exact frame i hi
    have regsFit : ∀j∈editRegisters,j<63 := by
      intro j hj
      simp [editRegisters] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨d,loads,args,_,di,doo,heap⟩:=native_save_and_restore_errata_call_frame.2.1
      R base 4 editRegisters [rb,wb,mid,row] u (by decide)
      (by change 149<R;exact big) up rfl (by decide) regsFit small uframe
    refine ⟨d,.seq put loads,args 0 48 rb rfl rfl,args 1 47 wb rfl rfl,args 2 58 mid rfl rfl,args 3 59 row rfl rfl,
      di,doo,?_⟩
    intro j h
    have h' : j≠63 ∧ j∉editRegisters := by simpa only [List.mem_cons,not_or] using h
    exact (heap j h'.2).trans (same j h'.1)
  · intro R a b tmp rw wb mid row root s large rootFit indexed original
    let d:=s.put rootCell root
    have dstFit : rootCell<R := by change 144<R;change 160<R at large;omega
    have dstLow : 128 ≤ rootCell := by decide
    have stored : BEval R refresh s 1 d := by
      change BEval R (.store (.lit rootCell) (.load (.lit directory))) s 1 (s.put rootCell root)
      rw [←indexed]
      exact .store dstFit (Or.inr dstLow) ⟨large,Or.inr (by change 128 ≤ directory;decide),indexed.symm ▸ rootFit⟩
    have keep (j : ℕ) (h : j≠rootCell) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne h]
    refine ⟨d,stored,?_,rfl,rfl,keep⟩
    intro i hi
    have bound : i<8 := hi
    have ix : (⟨i,bound⟩ : Fin 8).val = i := rfl
    by_cases h : i=3
    · subst i
      simpa [d,NatState.put,rootCell] 
    · rw [keep _ (by change 141+i≠144;omega),original ⟨i,bound⟩ h]
      interval_cases i <;> first | rfl | omega
  · refine ⟨by dsimp [Cmd.room,Expr.need];decide,(native_save_and_restore_errata_call_frame.2.2 4 editRegisters (by
      intro j hj
      simp [editRegisters] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> decide)).2⟩
  · dsimp [refresh,Cmd.room,Expr.need];decide
