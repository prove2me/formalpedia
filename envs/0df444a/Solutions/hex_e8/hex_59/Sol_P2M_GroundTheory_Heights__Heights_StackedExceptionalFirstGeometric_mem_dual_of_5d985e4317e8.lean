-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dual_of_5d985e4317e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:07:26.964781+00:00
-- url     : https://prove2.me/submissions/6aa37e09-3314-4dd5-b1e5-efdddd140f6d

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_decomp_3dc8e05e4f35

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution {F F' : HermLattice K i} (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {ψ : Fin i → K} (hψ : ψ ∈ dualLattice F')
    (hψy : ψ ⬝ᵥ y ∈ (algebraMap (𝓞 K) K).range) : ψ ∈ dualLattice F := by
  intro x hx
  obtain ⟨z, hz, μ, rfl⟩ := exists_decomp hle hcov hyF hy hx
  rw [dotProduct_add, dotProduct_smul]
  obtain ⟨r, hr⟩ := hψ z hz
  obtain ⟨s, hs⟩ := hψy
  exact ⟨r + μ * s, by rw [map_add, map_mul, hr, hs, Algebra.smul_def]⟩
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
