-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.eq_zero_of_iteratedDeriv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:16:39.067799+00:00
-- url     : https://prove2.me/submissions/fa1e3d88-8046-4c93-b1b6-e59bbd78f1a5

import Mathlib
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Filter Topology Polynomial
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (h0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0) (t : ℝ) : f t = 0 := by
  have htop : analyticOrderAt f 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun k => ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf 0 (Set.mem_univ _))).2
      fun i _ => h0 i
  have hev : f =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.1 htop
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) hev
    (Set.mem_univ t)
end GroundTheory.Automorphic.IsExpLieAlgebra
