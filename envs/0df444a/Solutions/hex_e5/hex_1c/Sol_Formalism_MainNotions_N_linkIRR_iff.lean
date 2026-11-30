-- Prove2me | solution 1 for Formalism.MainNotions.N.linkIRR_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:01:40.605795+00:00
-- url     : https://prove2.me/submissions/ae471f00-bb90-4e70-8ef7-37b02a43e708

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : LinkIRR Fm ↔ DelpNonnegF Fm ∧ Formalism.MainNotions.ArithmeticCylinders.FamilyExpDeficitBound' Fm := by
  constructor
  · rintro ⟨x0, hx⟩
    exact ⟨⟨x0, fun x hx0 i => (hx x hx0 i).1⟩, ⟨x0, fun x hx0 i => (hx x hx0 i).2⟩⟩
  · rintro ⟨⟨x1, h1⟩, ⟨x2, h2⟩⟩
    exact ⟨max x1 x2, fun x hx i =>
      ⟨h1 x (le_of_max_le_left hx) i, h2 x (le_of_max_le_right hx) i⟩⟩
end Formalism.MainNotions.N
