-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubmodules_prodSet_homog_371405dd4b2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:23.465045+00:00
-- url     : https://prove2.me/submissions/f65a134a-5a9f-4cdb-89ad-3d33204fb920

import Mathlib
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_a5.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubquot
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_64.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubmodules

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GradedSubmodules
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GradedSubmodules
theorem _root_.solution {𝓜 : (K → ℤ) → Submodule S M} (hM : KH.IsMGraded S ι 𝓜) (P : Ideal (MRingOver S ι)) :
    ∀ y ∈ prodSet 𝓜 P, ∃ c, y ∈ 𝓜 c := by
  rintro _ ⟨p, a, m, c, hp, -, hm, rfl⟩
  exact ⟨_, hM.2 a c p m hp hm⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.GradedSubmodules
