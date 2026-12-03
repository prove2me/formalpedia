-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.norm_mul_hsD_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:11.580088+00:00
-- url     : https://prove2.me/submissions/740042f8-1993-4db1-9162-2097aa1bdedf

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Theorems.hex_a9.hex_76.Thm_GroundTheory_Automorphic_Sobolev_hsD_mul_sub_le
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_6c.hex_f5.Thm_GroundTheory_Automorphic_Sobolev_hsD_const_mul
import Theorems.hex_ba.hex_13.Thm_GroundTheory_Automorphic_Sobolev_hsD_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ)
    (x : 𝔼) :
    ‖f x‖ * hsD k g x ≤ hsD k (fun y ↦ f y * g y) x +
      ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by
  have hfg : ContDiff ℝ ∞ (fun y ↦ f y * g y) := hf.mul hg
  have hr : ContDiff ℝ ∞ (fun y ↦ f y * g y - f x * g y) := hfg.sub (contDiff_const.mul hg)
  have e : (fun y ↦ f x * g y) = fun y ↦ f y * g y - (f y * g y - f x * g y) := by
    funext y
    ring
  rw [← hsD_const_mul hg, e]
  exact (hsD_sub_le hfg hr k x).trans (add_le_add le_rfl (hsD_mul_sub_le hf hg k x))
end GroundTheory.Automorphic.Sobolev
