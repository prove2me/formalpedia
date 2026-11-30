-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.Sys.cocAff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:59.047419+00:00
-- url     : https://prove2.me/submissions/10cd7a9f-56cf-4655-8b3e-9155dc7b81ea

import Definitions.hex_31.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCutHoc
import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
attribute [instance] Sys.ord
variable {d : ℕ}
namespace LateralTheory.CohomologicalPurity.TubeCut
namespace Sys
theorem _root_.solution {P : SP d} (S : Sys P) : Coc (S.aff ⋙ yoneda) fun j => yoneda.map (S.V j).2.fromSpec := fun j k f =>
  (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map ((S.V k).2.map_fromSpec (S.V j).2 (homOfLE (S.mono f.le)).op))
end Sys
end LateralTheory.CohomologicalPurity.TubeCut
