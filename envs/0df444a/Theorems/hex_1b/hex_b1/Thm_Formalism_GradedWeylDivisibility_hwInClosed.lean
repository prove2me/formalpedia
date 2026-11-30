-- Prove2me | Theorems.hex_1b.hex_b1.Thm_Formalism_GradedWeylDivisibility_hwInClosed
-- name    : Formalism.GradedWeylDivisibility.hwInClosed
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:59:06.618818+00:00
-- url     : https://prove2.me/theorems/1bb1cd61-7e6c-4b6c-8cab-07c0c60aa2a7
-- title:
--   Graded Weyl Divisibility: hw In Closed
-- statement:
--   The Graded Weyl Divisibility construction uses the hw In Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FinalB.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FinalB.lean#L22-L22

import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_ba.hex_ac.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_HWLine
import Definitions.hex_99.hex_71.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_HWLineTall
import Definitions.hex_5a.hex_ae.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQPos
import Definitions.hex_8a.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQBilin
import Definitions.hex_0d.hex_a8.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowDivAdj
import Definitions.hex_f1.hex_55.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_RowDivClosedGraded
import Definitions.hex_75.hex_f3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_HWInClosed
import Definitions.hex_0f.hex_91.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaTallZero
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_55.hex_10.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_WeylEqNablaQ
import Definitions.hex_51.hex_f5.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_WeylRationalOf
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GradedWeylDivisibility

theorem Formalism.GradedWeylDivisibility.hwInClosed : HWInClosed := by sorry
