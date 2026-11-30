-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_span_of_forall_e663c42c5e53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:21.859266+00:00
-- url     : https://prove2.me/submissions/92c582bd-998c-457d-bcc2-3db38423716f

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords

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
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
theorem _root_.solution {𝔪 B : Ideal (𝓞 K)} {π : 𝓞 K} (hπ0 : π ≠ 0) (hB : Ideal.span {π} = 𝔪 * B)
    {φ : Fin i → K} (hφ : ∀ x ∈ F.lattice, ∃ c ∈ 𝔪, algebraMap (𝓞 K) K c = φ ⬝ᵥ x) :
    φ ∈ Submodule.span ℤ {ψ | ∃ c : 𝓞 K, Ideal.Quotient.mk 𝔪 c = 0 ∧ ∃ χ ∈ dualLattice F,
      ψ = algebraMap (𝓞 K) K c • χ} := by
  have hπK : algebraMap (𝓞 K) K π ≠ 0 := by simpa using hπ0
  have key : ∀ z ∈ 𝔪 * B, (algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K π) • φ ∈
      Submodule.span ℤ {ψ | ∃ c : 𝓞 K, Ideal.Quotient.mk 𝔪 c = 0 ∧ ∃ χ ∈ dualLattice F,
        ψ = algebraMap (𝓞 K) K c • χ} := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      have hχ : (algebraMap (𝓞 K) K b / algebraMap (𝓞 K) K π) • φ ∈ dualLattice F := by
        intro x hx
        obtain ⟨c, hc𝔪, hc⟩ := hφ x hx
        have hcb : c * b ∈ Ideal.span {π} := by
          rw [hB]
          exact Ideal.mul_mem_mul hc𝔪 hb
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hcb
        refine ⟨r, ?_⟩
        have h2 := congrArg (algebraMap (𝓞 K) K) hr
        simp only [map_mul] at h2
        rw [smul_dotProduct, ← hc, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hπK]
        linear_combination h2
      refine Submodule.subset_span ⟨a, Ideal.Quotient.eq_zero_iff_mem.mpr ha, _, hχ, ?_⟩
      rw [smul_smul, map_mul, mul_div_assoc]
    · intro x y hx hy
      rw [map_add, add_div, add_smul]
      exact add_mem hx hy
  have hπB : π ∈ 𝔪 * B := by
    rw [← hB]
    exact Ideal.mem_span_singleton_self π
  have h1 := key π hπB
  rwa [div_self hπK, one_smul] at h1
end GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
