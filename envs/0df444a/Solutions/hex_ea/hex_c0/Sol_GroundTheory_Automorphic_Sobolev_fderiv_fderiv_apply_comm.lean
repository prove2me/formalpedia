-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.fderiv_fderiv_apply_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:21:38.23482+00:00
-- url     : https://prove2.me/submissions/5fb51c05-48c4-4370-923a-d6d3e4070e44

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_64.hex_0c.Thm_GroundTheory_Automorphic_Sobolev_contDiff_fderiv
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {g : 𝔼 → ℂ} (hg : ContDiff ℝ ∞ g) (x a b : 𝔼) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y b) x a = fderiv ℝ (fun y ↦ fderiv ℝ g y a) x b := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (contDiff_fderiv hg).differentiable (by simp) x
  have e : ∀ c d : 𝔼, fderiv ℝ (fun y ↦ fderiv ℝ g y d) x c = fderiv ℝ (fderiv ℝ g) x c d := by
    intro c d
    rw [fderiv_clm_apply hd (differentiableAt_const d)]
    simp
  rw [e, e]
  exact ((contDiff_infty.1 hg 2).contDiffAt.isSymmSndFDerivAt (by simp)) a b
end GroundTheory.Automorphic.Sobolev
