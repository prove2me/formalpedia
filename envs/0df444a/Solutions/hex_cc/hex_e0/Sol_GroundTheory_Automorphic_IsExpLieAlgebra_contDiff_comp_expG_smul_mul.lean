-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.contDiff_comp_expG_smul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T00:01:29.72219+00:00
-- url     : https://prove2.me/submissions/2052181c-50a7-4d6d-bde7-b3e5541d599d

import Mathlib
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_51.hex_1a.Def_GroundTheory_AutomorphicForms_GKModules_SmoothVectors
import Definitions.hex_79.hex_8c.Def_GroundTheory_AutomorphicForms_DixmierMalliavinSeries
import Theorems.hex_d7.hex_00.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_contMDiff_expG_smul_mul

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
open NormedSpace Set MeasureTheory
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {f : G → ℂ} (hf : letI := h.chartedSpace;
    ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ f) (X : 𝔤) (x : G) :
    ContDiff ℝ ∞ (fun t : ℝ => f (h.expG (t • X) * x)) := by
  let := h.chartedSpace
  exact (hf.comp (h.contMDiff_expG_smul_mul X x)).contDiff
end GroundTheory.Automorphic.IsExpLieAlgebra
