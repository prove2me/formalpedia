-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.convFun_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:24:03.547866+00:00
-- url     : https://prove2.me/submissions/6fea40ed-05f6-413e-9bd4-80cd809f49e5

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_8f.hex_6d.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convFun_def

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
theorem _root_.solution (c : ℂ) (f : Lp ℂ 2 μ) : convFun μ ψ (c • f) = c • convFun μ ψ f := by
  ext x
  simp [convFun_def, inner_smul_right]
end GroundTheory.Automorphic.CompactAbelianFourier
