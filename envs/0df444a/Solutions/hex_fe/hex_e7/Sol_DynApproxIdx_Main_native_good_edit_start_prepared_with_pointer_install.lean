-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_edit_start_prepared_with_pointer_install
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T02:09:58.24353+00:00
-- url     : https://prove2.me/submissions/945d333a-d07d-424c-be1b-da2c9d361852

import Definitions.hex_59.hex_44.Def_DynApproxIdx_Main_NativeGoodEditStartPreparedWithPointerInstall
import Theorems.hex_3f.hex_e3.Thm_DynApproxIdx_Main_native_good_edit_pointer_install
import Theorems.hex_5a.hex_a7.Thm_DynApproxIdx_Main_native_good_edit_start_prepared

open DynApproxIdx.Main
open RangeTree.RAM NativeGoodEditStartPreparedWithPointerInstall
open NativeGoodEditPointerInstall NativeGoodEditIngressProgram NativeGoodEditIngress
open NativeRejectedHardQuery DualPatchFringes NativeLetterIngress NativeEnterRejectedMode

theorem solution :
    NativeGoodEditStartPreparedWithPointerInstall.Spec := by
  intro R U inv B top i t L old T e s hgood valid radixFit roomBound reserve
    sTag sPos sRaw
  obtain ⟨d, installRun, good, oldPtr, newPtr⟩ :=
    native_good_edit_pointer_install R U inv B top t L old T s hgood
  have dEq : d = (s.put oldMiddle (middle U)).put newMiddle (middle U) := by
    have general : ∀ {n d},
        BEval R (Cmd.seq (.store (.lit oldMiddle) (.lit (middle U)))
          (.store (.lit newMiddle) (.lit (middle U)))) s n d →
        d = (s.put oldMiddle (middle U)).put newMiddle (middle U) := by
      intro n d h
      cases h with
      | seq first second =>
        cases first
        cases second
        rfl
    exact general installRun
  let s' := d.put flagCell 1
  have mem4 : s'.mem 4 = (s.put flagCell 1).mem 4 := by
    simp [s', dEq, flagCell, NativeRejectedHardQuery.flagCell,
      NativeEnterRejectedMode.middle, FixedScaleController.header, NatState.put, oldMiddle, newMiddle]
  have mem45 : s'.mem 45 = (s.put flagCell 1).mem 45 := by
    simp [s', dEq, flagCell, NativeRejectedHardQuery.flagCell,
      NativeEnterRejectedMode.middle, FixedScaleController.header, NatState.put, oldMiddle, newMiddle]
  have mem46 : s'.mem 46 = (s.put flagCell 1).mem 46 := by
    simp [s', dEq, flagCell, NativeRejectedHardQuery.flagCell,
      NativeEnterRejectedMode.middle, FixedScaleController.header, NatState.put, oldMiddle, newMiddle]
  have sTag' : s'.mem 4 = e.tag := mem4.trans sTag
  have sPos' : s'.mem 45 = i := mem45.trans sPos
  have sRaw' : e.rawInput s' := by
    cases e with
    | insertion x =>
        change s'.mem 46 = x
        rw [mem46]
        exact sRaw
    | deletion => trivial
  obtain ⟨cost, words, s₀, u, d', L', costBound, wordBound, prepRun, prepared⟩ :=
    native_good_edit_start_prepared R U inv B top i t L old T e d good valid radixFit
      roomBound reserve sTag' sPos' sRaw' oldPtr newPtr
  refine ⟨cost, words, s₀, u, d', L', costBound, wordBound, ?_, prepared⟩
  change BEval R (Cmd.seq (NativeGoodEditPointerInstall.program U)
    (Cmd.seq (NativeGoodEditIngressProgram.program U inv) NativeStartEditDirectory.program))
    s (7+cost) d'
  have htime : 7+cost = 2+(5+cost) := by omega
  rw [htime]
  exact Executes.seq installRun prepRun

