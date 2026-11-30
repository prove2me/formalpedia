-- Prove2me | solution 1 for GlobalTheory.QuasiPshTruncation.levi_nonneg_add_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:37.651124+00:00
-- url     : https://prove2.me/submissions/ddbdafd9-69ab-4e79-9365-283046933700

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
import Theorems.hex_1a.hex_e5.Thm_GlobalTheory_QuasiPshTruncation_levi_real_comp
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GlobalTheory.QuasiPshTruncation
theorem _root_.solution {φ F : (ι → ℂ) → ℝ} {G : ℝ → ℝ} {z w : ι → ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (hF : ContDiffAt ℝ 2 F z) (hG : ContDiff ℝ 2 G)
    (hG1 : 0 ≤ deriv G (F z)) (hG1' : deriv G (F z) ≤ 1) (hG2 : 0 ≤ deriv (deriv G) (F z))
    (h0 : 0 ≤ levi φ z w) (h1 : 0 ≤ levi (fun y => φ y + F y) z w) :
    0 ≤ levi (fun y => φ y + G (F y)) z w := by
  have hGF : ContDiffAt ℝ 2 (G ∘ F) z := hG.contDiffAt.comp z hF
  have e1 := levi_add_smul 1 hφ hGF w
  have e2 := levi_add_smul 1 hφ hF w
  simp only [one_mul, Function.comp_apply] at e1 e2
  rw [e1, levi_real_comp hF hG w]
  rw [e2] at h1
  have hq : 0 ≤ (fderiv ℝ F z w) ^ 2 + (fderiv ℝ F z (Complex.I • w)) ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hG1') h0, mul_nonneg hG1 h1, mul_nonneg hG2 hq]
end GlobalTheory.QuasiPshTruncation
