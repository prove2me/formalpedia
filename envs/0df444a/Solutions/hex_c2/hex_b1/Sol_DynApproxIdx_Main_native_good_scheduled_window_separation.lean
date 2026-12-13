-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_window_separation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T11:10:01.9021+00:00
-- url     : https://prove2.me/submissions/810b1010-d082-44c6-8ff2-9c2f8f7c9b32

import Definitions.hex_8b.hex_7a.Def_DynApproxIdx_Main_NativeGoodScheduledWindowSeparation

open DynApproxIdx.Main
open NativeGoodScheduledWindowSeparation NativeExecuteEditLayer NativeExecutePatchPair
open NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries
open NativeAdvanceEditPatchHeader NativeEmitParentPatch NativeEnterRejectedMode

theorem solution :
    NativeGoodScheduledWindowSeparation.Spec := by
  intro b s power fallbackU H p hs hp hpower hscale hH hPlan
  have hmid : 69*arenaSize b power s+77 ≤ middle fallbackU := by
    unfold middle
    omega
  intro j hj
  rcases hPlan j hj with ⟨hU, hphase, hbank, hnewMiddle, hlower⟩
  have hleft : (p j).left.limit = middle fallbackU - 4 := by
    calc
      (p j).left.limit = oldEnd (p j).bank (p j).current.U (p j).current.pass := by
        simp [NativeExecuteEditLayer.Plan.left, NativeEmitParentPatch.window]
      _ = oldEnd (NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j)
          (arenaSize b power s) j := by rw [hU, hphase, hbank]
      _ = middle fallbackU - 4 := by
        have hparity : j%2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt j (by omega))
        have hparityMul : 2*arenaSize b power s*(j%2) ≤ 2*arenaSize b power s := by
          calc
            2*arenaSize b power s*(j%2) ≤ 2*arenaSize b power s*1 :=
              Nat.mul_le_mul_left (2*arenaSize b power s) hparity
            _ = 2*arenaSize b power s := by simp
        have hneed : arenaSize b power s+4+2*arenaSize b power s*(j%2) ≤ middle fallbackU := by
          unfold middle
          omega
        change NativeAdvanceEditPatchHeader.bankBase
          (NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j)
          (arenaSize b power s) j + arenaSize b power s = middle fallbackU - 4
        unfold NativeAdvanceEditPatchHeader.bankBase NativeGoodFallbackPatchBankWindow.bank
        omega
  have hright : (p j).right.source = middle fallbackU-3*(p j).edges.lower.toList.length := by
    simpa [NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window, hnewMiddle]
  rw [hleft, hright]
  have hlarge : 4 ≤ middle fallbackU := by omega
  omega

