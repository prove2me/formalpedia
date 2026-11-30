-- Prove2me | solution 1 for PositivityTheory.KB.NaturalTheta.pz_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:44.532508+00:00
-- url     : https://prove2.me/submissions/b78d64bb-ffbc-4114-9903-ba2825a05396

import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains
import Definitions.hex_0d.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ICyclesInjective
import Theorems.hex_1e.hex_d0.Thm_PositivityTheory_KB_NaturalTheta_i_cz
import Theorems.hex_56.hex_ab.Thm_PositivityTheory_KB_NaturalTheta_iCycles_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory groupHomology UpperTheory.V.KL Finsupp
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable (G : Type) [Group G]
variable (k : ℕ)
set_option backward.isDefEq.respectTransparency false
namespace PositivityTheory.KB.NaturalTheta
theorem _root_.solution : Function.Surjective (pz G k) := by
  intro y
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (π (Rep.trivial ℤ G ℤ) (k + 1))).1 inferInstance y
  have hc : (iCycles (Rep.trivial ℤ G ℤ) (k + 1)).hom c ∈ LinearMap.ker (Dz G k) := by
    rw [LinearMap.mem_ker, ← d_hom]
    have := congrArg (fun φ => φ.hom c)
      ((inhomogeneousChains (Rep.trivial ℤ G ℤ)).iCycles_d (k + 1) k)
    simpa [ModuleCat.hom_comp] using this
  refine ⟨⟨_, hc⟩, ?_⟩
  simp only [pz, LinearMap.coe_comp, Function.comp_apply]
  congr 1
  exact iCycles_injective G (k + 1) (i_cz G k _)
end PositivityTheory.KB.NaturalTheta
