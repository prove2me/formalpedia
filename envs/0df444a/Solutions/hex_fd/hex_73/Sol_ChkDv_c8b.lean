-- Prove2me | solution 1 for ChkDv.c8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:23:28.556128+00:00
-- url     : https://prove2.me/submissions/1e050e4c-7957-405f-9690-198b8328a7ba

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_c2.hex_f1.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ChkDv
open Formalism.BasicNotions
namespace ChkDv
theorem _root_.solution : PI.Dv.SameFormAllLevels → Formalism.MainNotions.PrimeDegreeVariant.SameFormAllLevels :=
  fun H K _ σ G _ _ T P0 h EE _ _ ρE M M' hr =>
    ⟨(H K σ G (toT T) (toP P0) h EE ρE (toM M) (toM M') hr).1,
     fun P => (H K σ G (toT T) (toP P0) h EE ρE (toM M) (toM M') hr).2 (toP P)⟩
end ChkDv
