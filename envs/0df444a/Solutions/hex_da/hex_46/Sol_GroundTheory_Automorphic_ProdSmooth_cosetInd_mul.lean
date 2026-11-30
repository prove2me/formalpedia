-- Prove2me | solution 1 for GroundTheory.Automorphic.ProdSmooth.cosetInd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:43:37.763613+00:00
-- url     : https://prove2.me/submissions/05f6f9a5-e99b-4059-b755-3d200812e217

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
import Theorems.hex_80.hex_dc.Thm_GroundTheory_Automorphic_ProdSmooth_cosetInd_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open Set MeasureTheory Measure Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.ProdSmooth
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {A : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (V : Subgroup B)
namespace GroundTheory.Automorphic.ProdSmooth
theorem _root_.solution (b y : B) {v : B} (hv : v ∈ V) : cosetInd V b (y * v) = cosetInd V b y := by
  rw [cosetInd_apply, cosetInd_apply]
  have : b⁻¹ * (y * v) ∈ V ↔ b⁻¹ * y ∈ V := by
    rw [← mul_assoc]; exact Subgroup.mul_mem_cancel_right V hv
  by_cases h : b⁻¹ * y ∈ V
  · rw [if_pos (this.2 h), if_pos h]
  · rw [if_neg (mt this.1 h), if_neg h]
end GroundTheory.Automorphic.ProdSmooth
