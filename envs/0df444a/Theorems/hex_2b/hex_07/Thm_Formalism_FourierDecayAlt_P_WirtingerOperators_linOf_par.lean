-- Prove2me | Theorems.hex_2b.hex_07.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_linOf_par
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.linOf_par
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:12:14.779271+00:00
-- url     : https://prove2.me/theorems/2b079341-1dfd-5b56-9ba3-bd765d01a8ac
-- title:
--   Wirtinger Operators: lin Of par
-- statement:
--   The Wirtinger Operators construction uses the lin Of par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnlyOfParts.lean#L220-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnlyOfParts.lean#L220-L240

import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Definitions.hex_fa.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfParts
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {j : ℕ}

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.linOf_par (hD : DzSlice) {T : (MJ j → E) → MJ j → E} (hT : ZOp T) : ParamComm (linOf hT) := by sorry
