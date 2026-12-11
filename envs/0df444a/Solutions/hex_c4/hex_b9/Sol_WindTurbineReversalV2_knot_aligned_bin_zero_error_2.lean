-- Prove2me | solution 2 for WindTurbineReversalV2.knot_aligned_bin_zero_error
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:22:13.291312+00:00
-- url     : https://prove2.me/submissions/1be41e41-2880-4518-8390-9b57d039396f

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_15.hex_9b.Thm_WindTurbineReversalV2_ipos_nonneg
import Theorems.hex_8e.hex_aa.Thm_WindTurbineReversalV2_wSum_const
import Theorems.hex_93.hex_86.Thm_WindTurbineReversalV2_wSum_mono
import Theorems.hex_3e.hex_3a.Thm_WindTurbineReversalV2_wSum_sub

open WindTurbineReversalV2

theorem solution (w v : Nat → Int) (n : Nat) (l h k : Int)
    (hw : ∀ i, i < n → 0 ≤ w i)
    (hsupp : ∀ i, i < n → l ≤ v i ∧ v i ≤ h)
    (hno_split : k ≤ l ∨ h ≤ k) :
    wSum w (fun i => ipos (v i - k)) n = ipos (wSum w v n - totW w n * k) := by
  rcases hno_split with hkl | hhk
  · have hpt : wSum w (fun i => ipos (v i - k)) n = wSum w (fun i => v i - k) n := by
      have hle1 := wSum_mono w (fun i => ipos (v i - k)) (fun i => v i - k) n hw (fun i hi => by
        have := (hsupp i hi).1; dsimp only [ipos]; split <;> omega)
      have hle2 := wSum_mono w (fun i => v i - k) (fun i => ipos (v i - k)) n hw (fun i _ => by
        dsimp only [ipos]; split <;> omega)
      omega
    have hge : totW w n * k ≤ wSum w v n := by
      rw [← wSum_const w k n]
      exact wSum_mono w (fun _ => k) v n hw (fun i hi => by have := (hsupp i hi).1; omega)
    rw [hpt, wSum_sub, wSum_const]
    dsimp only [ipos]; split <;> omega
  · have hpt : wSum w (fun i => ipos (v i - k)) n = 0 := by
      have h0 : wSum w (fun _ => (0 : Int)) n = 0 := by rw [wSum_const]; grind
      have hle1 := wSum_mono w (fun i => ipos (v i - k)) (fun _ => 0) n hw (fun i hi => by
        have := (hsupp i hi).2; dsimp only [ipos]; split <;> omega)
      have hle2 := wSum_mono w (fun _ => 0) (fun i => ipos (v i - k)) n hw (fun i _ => ipos_nonneg _)
      omega
    have hle : wSum w v n ≤ totW w n * k := by
      rw [← wSum_const w k n]
      exact wSum_mono w v (fun _ => k) n hw (fun i hi => by have := (hsupp i hi).2; omega)
    rw [hpt]
    dsimp only [ipos]; split <;> omega
