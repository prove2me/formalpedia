-- Prove2me | solution 1 for Formalism.MainNotions.N.rank_invariant_of_constancy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:08:09.201134+00:00
-- url     : https://prove2.me/submissions/136584c1-c61e-4ea3-a4b6-3f625764fae3

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_d7.hex_4f.Thm_Formalism_MainNotions_N_rank_invariant_at_localisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution {D : D7} (L : SizeData₂ D) (X : DivX D) (h42 : Formalism.MainNotions.SumRepresentations.Conclusion42 D)
    (hI : Rows.IsotInternal D.what₂) (hR : DV.MjRank D X) (hne : LocNe D) (h3 : Formalism.MainNotions.TwistedPlaces.adm3 L) :
    ∀ j ∈ SizeData₂.lifts D, L.dZ0 j = D.what₂.D0 := by
  intro j hj
  obtain ⟨i, rfl⟩ := hne j hj
  unfold TwistedPlaces.adm3 at h3
  have htw : D.what₂.muAt (D.nd.w i) ≠ D.what₂.mu0 := by
    first
      | exact D.nd.w_tw i
      | exact D.nd.tw i
      | exact D.nd.mu_ne i
      | exact D.nd.twisted i
      | exact D.nd.w_twisted i
      | exact D.nd.muAt_ne i
  rw [← h3 _ hj _ htw]
  exact rank_invariant_at_localisation L X h42 hI hR i
end Formalism.MainNotions.N
