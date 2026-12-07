-- Prove2me | solution 1 for GlobalTheory.ProjVar.integral_mul_fderiv_of_tsupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:33:17.71873+00:00
-- url     : https://prove2.me/submissions/a357acba-3e83-461e-970c-5e34f4621efc

import Mathlib
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Theorems.hex_18.hex_39.Thm_GlobalTheory_ProjVar_integrable_mul_of_tsupport
import Theorems.hex_14.hex_9f.Thm_GlobalTheory_ProjVar_contDiffOn_fderiv_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped ContDiff
open GlobalTheory GlobalTheory.ProjVar
variable {D : ℕ} {O : Set (V D)} {u χ : V D → ℝ}
namespace GlobalTheory.ProjVar
theorem _root_.solution (hO : IsOpen O) (hu : ContDiffOn ℝ 1 u O)
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) (a : V D) :
    ∫ v, u v * fderiv ℝ χ v a = -∫ v, fderiv ℝ u v a * χ v :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_tsupport hO (contDiffOn_fderiv_apply hO (n := 0) hu a).continuousOn
      hχ.continuous hc hs)
    (integrable_mul_of_tsupport hO hu.continuousOn
      ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ a)
      ((tsupport_fderiv_apply_subset ℝ a).trans hs))
    (integrable_mul_of_tsupport hO hu.continuousOn hχ.continuous hc hs)
    (fun _ hv => (hu.contDiffAt (hO.mem_nhds (hs hv))).differentiableAt one_ne_zero)
    (fun v _ => hχ.differentiable one_ne_zero v)
end GlobalTheory.ProjVar
