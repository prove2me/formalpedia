-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.diffOp_pdT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:45:05.504814+00:00
-- url     : https://prove2.me/submissions/50d3026f-0318-45aa-8d13-78e1830dd006

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_56.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pderiv
import Theorems.hex_d6.hex_8b.Thm_GroundTheory_Automorphic_Sobolev_dT_congr_of_eventuallyEq
import Theorems.hex_4d.hex_63.Thm_GroundTheory_Automorphic_Sobolev_dT_sum
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f6.hex_70.Thm_GroundTheory_Automorphic_Sobolev_pdT_pderiv_comm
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
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α)) {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {k : ℕ} (I : Fin k → Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    diffOp A a (pdT I u) x = ∑ α ∈ A, (a α x * pdT I (pderiv α u) x -
      pdT I (fun y ↦ a α y * pderiv α u y) x) := by
  have h0 : pdT I (diffOp A a u) x = 0 := by
    have hev : diffOp A a u =ᶠ[nhds x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hU.mem_nhds hx] with y hy using hPu y hy
    rw [pdT, dT_congr_of_eventuallyEq hev]
    simp [dT]
  have hsum : pdT I (diffOp A a u) x = ∑ α ∈ A, pdT I (fun y ↦ a α y * pderiv α u y) x := by
    have e : diffOp A a u = fun y ↦ ∑ α ∈ A, a α y * pderiv α u y := rfl
    rw [e, pdT, dT_sum A _ (fun α hα ↦ (ha α hα).mul (contDiff_pderiv hu α))]
    rfl
  have hD : diffOp A a (pdT I u) x = ∑ α ∈ A, a α x * pdT I (pderiv α u) x := by
    simp only [diffOp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [pdT_pderiv_comm hu I α]
  rw [hD, Finset.sum_sub_distrib, ← hsum, h0, sub_zero]
end GroundTheory.Automorphic.Sobolev
