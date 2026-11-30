-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.continuous_rconvQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:37:20.717994+00:00
-- url     : https://prove2.me/submissions/f54bd0e1-31cf-42cd-a1c1-0a1d8c868506

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Theorems.hex_e9.hex_b0.Thm_GroundTheory_Automorphic_RightCosetSpace_continuous_rconv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant]
variable [IsFiniteMeasureOnCompacts μ]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ μ)) : Continuous (rconvQ Γ μ f φ) :=
  (isOpenQuotientMap_mk Γ).isQuotientMap.continuous_iff.2 (continuous_rconv Γ μ f φ)
end GroundTheory.Automorphic.RightCosetSpace
