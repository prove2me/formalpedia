-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_annIdeal_isMaximal_04f4b1c38a41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:07:51.671201+00:00
-- url     : https://prove2.me/submissions/ab3863ab-5c68-402e-9ef3-c1fcfc9f6a0d

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Theorems.hex_71.hex_99.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa
import Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43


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
open NumberField StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalResidueExists
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalResidueExists
theorem _root_.solution (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {φc : Fin i → K} (hc : φc ∈ dualLattice F') (hc' : φc ∉ dualLattice F) : (annIdeal F φc).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => hc' ?_, fun J x hle hx hxJ => ?_⟩
  · have := mem_annIdeal.mp h
    rwa [map_one, one_smul] at this
  obtain ⟨l, hl⟩ := exists_sub_mem_dual hlt hcov (smul_mem_dual F' x hc) (mem_annIdeal.not.mp hx) hc
  have h1 : 1 - l * x ∈ annIdeal F φc := by
    rw [mem_annIdeal, map_sub, map_one, map_mul, sub_smul, one_smul, mul_smul]
    exact hl
  have h2 := J.add_mem (hle h1) (J.mul_mem_left l hxJ)
  rwa [sub_add_cancel] at h2
end GroundTheory.Heights₂.Heights.StackedExceptionalResidueExists
