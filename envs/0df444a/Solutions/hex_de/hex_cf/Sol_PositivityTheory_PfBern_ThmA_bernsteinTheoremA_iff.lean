-- Prove2me | solution 1 for PositivityTheory.PfBern.ThmA.bernsteinTheoremA_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:51:28.992726+00:00
-- url     : https://prove2.me/submissions/74421f57-15a5-4fdc-a0db-2d272ced67ba

import Mathlib
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_37.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_ConjugationInvariantDistributions_TheoremA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace PositivityTheory.PfBern.ThmA
theorem _root_.solution : BernsteinTheoremA ↔ BernsteinTheoremA' := by
  constructor
  · intro H k _ _ _ _ n D hD g f
    exact H k n D hD g (Subgroup.mem_top g) f
  · intro H k _ _ _ _ n D hD g _ f
    exact H k n D hD g f
end PositivityTheory.PfBern.ThmA
