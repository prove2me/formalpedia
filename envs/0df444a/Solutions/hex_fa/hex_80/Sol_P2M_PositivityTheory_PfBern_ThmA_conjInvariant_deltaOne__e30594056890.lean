-- Prove2me | solution 1 for P2M_PositivityTheory_PfBern_ThmA_conjInvariant_deltaOne__e30594056890
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:32.63271+00:00
-- url     : https://prove2.me/submissions/da9c59d4-d585-4542-ad95-f8bee2c9f2d8

import Mathlib
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_37.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_ConjugationInvariantDistributions_TheoremA
import Theorems.hex_7c.hex_5f.Thm_PositivityTheory_PfBern_ThmA_conjInvariant_deltaOne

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
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) :
    ConjInvariant (Mir k n) (deltaOne (G := GL (Fin (n + 1)) k)) ∧
      ConjInvariant ⊤ (deltaOne (G := GL (Fin (n + 1)) k)) :=
  ⟨conjInvariant_deltaOne _, conjInvariant_deltaOne _⟩
end PositivityTheory.PfBern.ThmA
