-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_distinct_pointer_install
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T14:27:38.054916+00:00
-- url     : https://prove2.me/submissions/8eb168a7-088c-413f-b3b9-b216f089ce91

import Definitions.hex_87.hex_07.Def_DynApproxIdx_Main_NativeGoodDistinctPointerInstall

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodDistinctPointerInstall
open DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativePatchRelay
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeGoodDistinctPointerInstall.Spec := by
  intro R ops ts L parseNames e i bo bn u d L' window hbo hbn hboR hbnR
  let a := d.put DualPatchFringes.oldMiddle bo
  let d' := a.put DualPatchFringes.newMiddle bn
  have hfirst : BEval R (.store (.lit DualPatchFringes.oldMiddle) (.lit bo)) d 1 a := by
    change BEval R (.store (.lit DualPatchFringes.oldMiddle) (.lit bo)) d 1
      (d.put DualPatchFringes.oldMiddle bo)
    have addrFit : DualPatchFringes.oldMiddle < R := by
      norm_num [DualPatchFringes.oldMiddle]
      omega
    exact .store (by simpa [Expr.small, DualPatchFringes.oldMiddle] using addrFit)
      (.inr (by decide : 128 ≤ DualPatchFringes.oldMiddle)) hboR
  have hsecond : BEval R (.store (.lit DualPatchFringes.newMiddle) (.lit bn)) a 1 d' := by
    change BEval R (.store (.lit DualPatchFringes.newMiddle) (.lit bn)) a 1
      (a.put DualPatchFringes.newMiddle bn)
    have addrFit : DualPatchFringes.newMiddle < R := by
      norm_num [DualPatchFringes.newMiddle]
      omega
    exact .store (by simpa [Expr.small, DualPatchFringes.newMiddle] using addrFit)
      (.inr (by decide : 128 ≤ DualPatchFringes.newMiddle)) hbnR
  have heval : BEval R (NativeGoodDistinctPointerInstall.program bo bn) d 2 d' := by
    simpa [NativeGoodDistinctPointerInstall.program, d', a] using hfirst.seq hsecond
  have hframe : ∀ j, j ≠ DualPatchFringes.oldMiddle →
      j ≠ DualPatchFringes.newMiddle → d'.mem j = d.mem j := by
    intro j hjOld hjNew
    change Function.update (Function.update d.mem 149 bo) 150 bn j = d.mem j
    have hjNew' : j ≠ 150 := by simpa [DualPatchFringes.newMiddle] using hjNew
    have hjOld' : j ≠ 149 := by simpa [DualPatchFringes.oldMiddle] using hjOld
    rw [Function.update_of_ne hjNew', Function.update_of_ne hjOld']
  have oldPtr : d'.mem DualPatchFringes.oldMiddle = bo := by
    simp [d', a, NatState.put, DualPatchFringes.oldMiddle, DualPatchFringes.newMiddle]
  have newPtr : d'.mem DualPatchFringes.newMiddle = bn := by
    simp [d', NatState.put, DualPatchFringes.newMiddle]
  rcases window with ⟨texts, name', stable, canonical, named, oldWords, newWords⟩
  have oldWords' : wordsAt d'.mem bo
      (source (NativePatchRelay.spelling L') (fun _ => false)
        (List.map name' (List.replicate e.oldLength
          (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i))))) := by
    intro k hk
    have same := hframe (bo + k)
      (by norm_num [DualPatchFringes.oldMiddle]; omega)
      (by norm_num [DualPatchFringes.newMiddle]; omega)
    rw [same]
    exact oldWords k hk
  have newWords' : wordsAt d'.mem bn
      (source (NativePatchRelay.spelling L') (fun _ => false)
        (List.map name' (List.replicate e.newLength
          (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i))))) := by
    intro k hk
    have same := hframe (bn + k)
      (by norm_num [DualPatchFringes.oldMiddle]; omega)
      (by norm_num [DualPatchFringes.newMiddle]; omega)
    rw [same]
    exact newWords k hk
  refine ⟨d', heval, oldPtr, newPtr, ?_, hframe⟩
  exact ⟨texts, name', stable, canonical, named, oldWords', newWords'⟩
