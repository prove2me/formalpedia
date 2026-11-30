-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.kernelHessian_quadratic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:50:32.739178+00:00
-- url     : https://prove2.me/submissions/bcfcfa68-3092-4e73-b152-c116fc77b269

import Definitions.hex_1a.hex_1c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Definitions.hex_c9.hex_80.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelHessianStructure
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_ea.hex_58.Thm_O3_Stage3Anchor_hasDerivAt_objectiveLine
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_17.hex_38.Thm_O3_pairing_comm
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c2.hex_58.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lowerKernelPhi_convex
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_7b.hex_c6.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_kernelGradientVector
import Theorems.hex_c0.hex_2b.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_lowerKernelPhi_coordinateGradient
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r)
    {d : ℕ} (x e : Point d) :
    0 ≤ O3.pairing e (kernelHessian r theta x e) := by
  let line : ℝ → ℝ :=
    O3.Stage3Anchor.objectiveLine (lowerKernelPhi (d := d) r theta) x (x + e)
  let lineGrad : ℝ → ℝ := fun t ↦
    O3.pairing (kernelGradientVector r theta
      (AffineMap.lineMap x (x + e) t)) e
  have hconvLine : ConvexOn ℝ Set.univ line := by
    have hc := (lowerKernelPhi_convex (d := d)
      (by linarith : 1 ≤ r) htheta).comp_affineMap
        (AffineMap.lineMap x (x + e))
    change ConvexOn ℝ Set.univ
      ((lowerKernelPhi (d := d) r theta) ∘ AffineMap.lineMap x (x + e))
    simpa only [Set.preimage_univ] using hc
  have hlineDeriv (t : ℝ) : HasDerivAt line (lineGrad t) t := by
    have h := O3.Stage3Anchor.hasDerivAt_objectiveLine
      (lowerKernelPhi_coordinateGradient (d := d) hr htheta htr) x (x + e) t
    simpa [line, lineGrad] using h
  have hmonoDeriv : Monotone (deriv line) := by
    have hm := hconvLine.monotoneOn_deriv
      (fun t _ ↦ (hlineDeriv t).differentiableAt)
    intro a b hab
    exact hm (Set.mem_univ a) (Set.mem_univ b) hab
  have hderivEq : deriv line = lineGrad := by
    funext t
    exact (hlineDeriv t).deriv
  have hmonoGrad : Monotone lineGrad := by
    rw [← hderivEq]
    exact hmonoDeriv
  have hsecond : HasDerivAt lineGrad
      (O3.pairing (kernelHessian r theta x e) e) 0 := by
    have hpath := AffineMap.hasDerivAt_lineMap
      (a := x) (b := x + e) (x := (0 : ℝ))
    have hgRaw := (hasFDerivAt_kernelGradientVector hr htheta htr
      (AffineMap.lineMap x (x + e) 0)).comp 0 hpath.hasFDerivAt
    have hg : HasFDerivAt
        (kernelGradientVector r theta ∘ AffineMap.lineMap x (x + e))
        ((kernelHessian r theta x).comp
          (ContinuousLinearMap.toSpanSingleton ℝ e)) 0 := by
      simpa using hgRaw
    have hp := (pairingCLM e).hasFDerivAt.comp 0 hg
    simpa [lineGrad, Function.comp_def, pairingCLM_apply,
      ContinuousLinearMap.toSpanSingleton_apply, O3.pairing_comm] using
        hp.hasDerivAt
  have hn := hmonoGrad.deriv_nonneg (x := (0 : ℝ))
  rw [hsecond.deriv] at hn
  simpa [O3.pairing_comm] using hn
end V7.Stage5AboveTwoLowerS5A2Envelope
