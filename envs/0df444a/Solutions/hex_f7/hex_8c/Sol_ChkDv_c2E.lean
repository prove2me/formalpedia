-- Prove2me | solution 1 for ChkDv.c2E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:33.84195+00:00
-- url     : https://prove2.me/submissions/aed2f999-2e4a-4edf-957c-1d6078630b71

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
theorem _root_.solution : PI.Dv.projection_lemma_base_level ↔ Formalism.MainNotions.PrimeDegreeVariant.projection_lemma_base_level := Iff.rfl
end ChkDv
