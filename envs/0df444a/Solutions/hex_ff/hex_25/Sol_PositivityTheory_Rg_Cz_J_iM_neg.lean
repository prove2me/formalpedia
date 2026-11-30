-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.iM_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:48:53.337916+00:00
-- url     : https://prove2.me/submissions/24f5ef1f-b741-4928-b5a9-807cc57c25d5

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_5d.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_FrameExistence_FrameHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
open PositivityTheory.Rg.Cz
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution (X : Matrix (Fin a) (Fin a) (Cinf E)) : iM (-X) = -iM X := smul_neg _ _
end PositivityTheory.Rg.Cz.J
