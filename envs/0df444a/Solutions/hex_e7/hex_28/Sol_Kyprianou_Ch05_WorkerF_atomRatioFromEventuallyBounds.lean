-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.atomRatioFromEventuallyBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:58:12.3845+00:00
-- url     : https://prove2.me/submissions/3d1ce784-baa8-45df-92f7-69ef61f3f525

import Theorems.hex_cd.hex_e3.Thm_Kyprianou_Ch05_WorkerF_doubleWindowSqueeze
import Theorems.hex_b6.hex_d1.Thm_Kyprianou_Ch05_WorkerF_atomWindowRatioLimits
import Theorems.hex_f1.hex_60.Thm_Kyprianou_Ch05_WorkerF_atomWindowWidthLimits
import Theorems.hex_8c.hex_7e.Thm_Kyprianou_Ch05_WorkerF_backwardRatio
import Theorems.hex_16.hex_6e.Thm_Kyprianou_Ch05_WorkerF_expWindowSlope
open MeasureTheory Filter Set
open scoped Topology
open Kyprianou.Ch05.WorkerF
set_option autoImplicit false

/-- Apply the two-window squeeze to the normalized tail ratios, first passing to large levels, then small widths and finally the multiplier approaching one. -/
theorem solution (p H : ℝ → ℝ) (d a : ℝ)
    (hH : ∀ x, 0 ≤ x → 0 < H x)
    (hr : ∀ h, 0 < h → Tendsto (fun x => H (x+h)/H x) atTop
      (nhds (Real.exp (-a*h))))
    (hbnd : ∀ᶠ c in nhdsWithin (1 : ℝ) (Iio 1),
      ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᶠ x in atTop,
        c*d*(H (x-h)/H x-1)/h ≤ p x/H x ∧
        p x/H x ≤ d*(1-H (x+h)/H x)/(h*c)) :
    Tendsto (fun x => p x/H x) atTop (nhds (d*a)) := by
  let lc := nhdsWithin (1 : ℝ) (Iio 1)
  let lh := nhdsWithin (0 : ℝ) (Ioi 0)
  have hh : ∀ᶠ h in lh, 0 < h := self_mem_nhdsWithin
  have hid : Tendsto (fun c : ℝ => c) lc (nhds 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcl : Tendsto (fun c : ℝ => c*d*a) lc (nhds (d*a)) := by
    have ht := (hid.mul_const d).mul_const a
    simpa only [one_mul] using ht
  have hcr : Tendsto (fun c : ℝ => d*a/c) lc (nhds (d*a)) := by
    have ht : Tendsto (fun c : ℝ => d*a/c) lc (nhds (d*a/1)) :=
      tendsto_const_nhds.div hid (one_ne_zero : (1 : ℝ) ≠ 0)
    simpa only [div_one] using ht
  apply doubleWindowSqueeze lc lh (fun x => p x/H x) (d*a)
    (fun c => c*d*a) (fun c => d*a/c)
    (fun c h => c*d*(Real.exp (a*h)-1)/h)
    (fun c h => d*(1-Real.exp (-a*h))/(h*c))
    (fun c h x => c*d*(H (x-h)/H x-1)/h)
    (fun c h x => d*(1-H (x+h)/H x)/(h*c)) hcl hcr
  · exact Eventually.of_forall fun c =>
      (atomWindowWidthLimits d a c (expWindowSlope a) (expWindowSlope (-a))).1
  · exact Eventually.of_forall fun c =>
      (atomWindowWidthLimits d a c (expWindowSlope a) (expWindowSlope (-a))).2
  · apply Eventually.of_forall
    intro c
    filter_upwards [hh] with h hpos
    exact atomWindowRatioLimits H d a c h (hr h hpos)
      (backwardRatio H a h hH (hr h hpos))
  · exact hbnd
