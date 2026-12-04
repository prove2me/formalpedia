-- Prove2me | solution 1 for Formalism.MainNotions.RT.volume_mass_family_of_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:40:53.740909+00:00
-- url     : https://prove2.me/submissions/c4244a8a-bdfa-4083-8303-8667252942dd

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Theorems.hex_21.hex_37.Thm_Formalism_MainNotions_RT_volumeY0EqualsMass_of_massRatio_of_genusMass
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
variable {eps : ℝ}
namespace Formalism.MainNotions.RT
theorem _root_.solution (Fm : FamP eps) (hU : ∀ D, MassRatioUnderVolume D) (hv : ∀ D, GenusMassUnderVolume D)
    (tVol : flipTwoThree.fam0 Fm StandardLattice.VolTie) : flipTwoThree.fam0 Fm StandardLattice.BaseVolumeEqualsMass := by
  obtain ⟨x0, hx⟩ := tVol
  exact ⟨x0, fun x h1 h2 i => volumeY0EqualsMass_of_massRatio_of_genusMass _ (hU _) (hv _) (hx x h1 h2 i)⟩
end Formalism.MainNotions.RT
