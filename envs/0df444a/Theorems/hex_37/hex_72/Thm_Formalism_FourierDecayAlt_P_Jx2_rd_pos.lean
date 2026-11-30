-- Prove2me | Theorems.hex_37.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx2_rd_pos
-- name    : Formalism.FourierDecayAlt.P.Jx2.rd_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:33:40.705795+00:00
-- url     : https://prove2.me/theorems/3772d703-804d-4783-83a8-04be1785c6e6
-- title:
--   Jx2: rd pos
-- statement:
--   The Jx2 construction uses the rd pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelSizesJointMean.lean#L439-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelSizesJointMean.lean#L439-L443

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Jx2
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open scoped nonZeroDivisors ComplexConjugate

theorem Formalism.FourierDecayAlt.P.Jx2.rd_pos (E : Type) [Field E] [NumberField E] [IsCMField E] : 0 < S6.rd E := by sorry
