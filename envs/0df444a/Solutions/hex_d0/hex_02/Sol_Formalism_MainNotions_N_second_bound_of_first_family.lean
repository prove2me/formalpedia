-- Prove2me | solution 1 for Formalism.MainNotions.N.second_bound_of_first_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:45.760719+00:00
-- url     : https://prove2.me/submissions/705a37bb-1259-4dd4-8482-5688c18114d9

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_c5.hex_17.Thm_Formalism_MainNotions_N_parX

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h2 : Formalism.MainNotions.ArithmeticCylinders.Conclusion2Family Fm) : Formalism.MainNotions.ArithmeticCylinders.FamilyExpDeficitBound' Fm := by
  obtain ⟨C, c, hc, o, ho, x0, h⟩ := h2
  obtain ⟨x1, h1⟩ := parX Fm C c o hc ho
  refine ⟨max x0 x1, fun x hx i => ?_⟩
  exact (h x (le_trans (le_max_left _ _) hx) i).trans (h1 x (le_trans (le_max_right _ _) hx) i)
end Formalism.MainNotions.N
