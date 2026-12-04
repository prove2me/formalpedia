-- Prove2me | Theorems.hex_1b.hex_e0.Thm_Formalism_CohomologicalDescent_ColumnMinorsFromPieri_columns_real_of_pieri_real
-- name    : Formalism.CohomologicalDescent.ColumnMinorsFromPieri.columns_real_of_pieri_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:55.503204+00:00
-- url     : https://prove2.me/theorems/1be05a6e-5e21-5ca9-9cb1-67c32bd765fa
-- title:
--   Column Minors From Pieri: columns real of pieri real
-- statement:
--   The Column Minors From Pieri construction uses the columns real of pieri real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ColumnsPieriSkeleton.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ColumnsPieriSkeleton.lean#L24-L27

import Definitions.hex_7b.hex_d6.Def_Formalism_PieriBlockIdeals_LemmaDGradedOfPieriReal
import Definitions.hex_c7.hex_32.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LemmaDSkeletonFour
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_32.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ColumnsPieriSkeleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.ColumnMinorsFromPieri
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem Formalism.CohomologicalDescent.ColumnMinorsFromPieri.columns_real_of_pieri_real : ColumnsRealOfPieriReal := by sorry
