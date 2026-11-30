-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_of_mem_ann_ed6cd613a91d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:45.763041+00:00
-- url     : https://prove2.me/submissions/5924595c-8201-4b28-a986-c8205957ece4

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
import Theorems.hex_74.hex_54.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_ann_0ca7d8c8cc60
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
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
theorem _root_.solution (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {μ : 𝓞 K} (hμ : μ ∈ ann F'.lattice y)
    {x : Fin i → K} (hx : x ∈ F.lattice) : μ • x ∈ F'.lattice := by
  obtain ⟨z, hz, ν, rfl⟩ := exists_decomp hle hcov hyF hy hx
  rw [smul_add, smul_comm μ ν]
  exact add_mem (F'.lattice.smul_mem μ hz) (F'.lattice.smul_mem ν (mem_ann.mp hμ))
end GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
