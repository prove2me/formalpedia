-- Prove2me | solution 1 for PositivityTheory.KB.NaturalTheta.Dz_Dz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:03.57955+00:00
-- url     : https://prove2.me/submissions/4e70c52d-79e2-402d-856c-3d792da12753

import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains
import Definitions.hex_0d.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ICyclesInjective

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
namespace PositivityTheory.KB.NaturalTheta
theorem _root_.solution (n : ℕ) : Dz G n ∘ₗ Dz G (n + 1) = 0 := by
  have := congrArg ModuleCat.Hom.hom (inhomogeneousChains.d_comp_d (Rep.trivial ℤ G ℤ) n)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at this
  exact this
end PositivityTheory.KB.NaturalTheta
