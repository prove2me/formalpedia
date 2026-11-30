-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.convOp_ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:50:22.456053+00:00
-- url     : https://prove2.me/submissions/126ef79b-fd88-4e49-a7c9-887e20086de9

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_e7.hex_6d.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convFun_apply
import Theorems.hex_44.hex_5c.Thm_GroundTheory_Automorphic_L2Kernel_kernelOp_toLp_apply_ae


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
variable (ψ : C(C, ℝ))
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution (f : Lp ℂ 2 μ) : convOp μ ψ f =ᵐ[μ] convFun μ ψ f := by
  filter_upwards [L2Kernel.kernelOp_toLp_apply_ae (memLp_kerFun μ ψ) f] with x hx
  rw [convOp, hx, convFun_apply]
  rfl
end GroundTheory.Automorphic.CompactAbelianFourier
