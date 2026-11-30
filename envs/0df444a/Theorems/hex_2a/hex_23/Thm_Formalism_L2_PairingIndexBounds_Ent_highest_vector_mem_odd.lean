-- Prove2me | Theorems.hex_2a.hex_23.Thm_Formalism_L2_PairingIndexBounds_Ent_highest_vector_mem_odd
-- name    : Formalism.L2.PairingIndexBounds.Ent.highest_vector_mem_odd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:30:12.472809+00:00
-- url     : https://prove2.me/theorems/2a2315b7-d689-4e30-bcb1-875bbefc70d1
-- title:
--   Ent: highest vector mem odd
-- statement:
--   The Ent construction uses the highest vector mem odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/HighestVectorFullHolds.lean#L162-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/HighestVectorFullHolds.lean#L162-L212

import Definitions.hex_08.hex_c1.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_UnitColsZero
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open UnitColumnMinors

theorem Formalism.L2.PairingIndexBounds.Ent.highest_vector_mem_odd : HvMemO := by sorry
