-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.kgD_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:53:39.307793+00:00
-- url     : https://prove2.me/submissions/98137196-bb9d-469b-9239-17d45a9fd128

import Definitions.hex_20.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgLieOpComm
import Definitions.hex_c3.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgCxDmatConj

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
omit [NumberField E]
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (Z : Matrix (Fin a) (Fin a) (Cinf E)) (hZ : star Z = -Z) (Y : Herm E a) :
    (kgD Z hZ Y).1 = Z * Y.1 - Y.1 * Z := rfl
end PositivityTheory.Rg.Cz
