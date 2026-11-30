-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integral_diag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:45:08.149871+00:00
-- url     : https://prove2.me/submissions/2c54aef5-cbe3-4543-8921-a5b05fbc2153

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_76.hex_99.Thm_GroundTheory_Automorphic_RightCosetSpace_finite_support_automorphicKernel
import Theorems.hex_6c.hex_6d.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_quotientMeasure
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk



set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ) :
    ∫ x, quotientKernel Γ f (x, x) ∂quotientMeasure Γ μ =
      ∫ x in fundamentalDomain Γ, ∑' γ : Γ, f (x⁻¹ * γ * x) ∂μ := by
  rw [integral_quotientMeasure]
  refine setIntegral_congr_fun (measurableSet_fundamentalDomain Γ) fun x _ => ?_
  rw [quotientKernel_mk, tsum_eq_finsum (finite_support_automorphicKernel Γ f (x, x))]
end GroundTheory.Automorphic.RightCosetSpace
