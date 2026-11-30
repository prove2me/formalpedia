-- Prove2me | Theorems.hex_26.hex_43.Thm_Formalism_HermitianLatticeCounting_P_gram_matrix_nondegenerate
-- name    : Formalism.HermitianLatticeCounting.P.gram_matrix_nondegenerate
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:36:29.291466+00:00
-- url     : https://prove2.me/theorems/264336f8-7263-4ed8-abce-bd6b48c19f90
-- title:
--   P: gram matrix nondegenerate
-- statement:
--   The P construction uses the gram matrix nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/LocalIntegralStructure.lean#L219-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/LocalIntegralStructure.lean#L219-L260

import Definitions.hex_6c.hex_6e.Def_Formalism_FlagUnipotentLattices_DetIndexProductHyperbolicInequality
import Definitions.hex_21.hex_4d.Def_Formalism_FlagUnipotentLattices_DetIndexProductPlacesInequalitySq
import Definitions.hex_3d.hex_5d.Def_Formalism_HyperbolicPlaceProducts_SecondLevelArithmeticNorm
import Definitions.hex_c2.hex_f7.Def_Formalism_HyperbolicPlaceProducts_ArithmeticCountRevised
import Definitions.hex_58.hex_84.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LocalIntegralStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Formalism.HermitianLatticeCounting.LocalIntegralStructure nonZeroDivisors
set_option linter.all false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open Matrix Polynomial

theorem Formalism.HermitianLatticeCounting.P.gram_matrix_nondegenerate : GramNondeg := by sorry
