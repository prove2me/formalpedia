-- Prove2me | Theorems.hex_14.hex_4d.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_EZ
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.zop_EZ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:49:32.819712+00:00
-- url     : https://prove2.me/theorems/144d55b5-a21d-5cb0-bf87-dc99ad123aac
-- title:
--   Wirtinger Operators: zop EZ
-- statement:
--   The Wirtinger Operators construction uses the zop EZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOnInvConjDet.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOnInvConjDet.lean#L66-L67

import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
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
variable (hR : ZOpRd)
include hR

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.zop_EZ {j : ℕ} (a b : Fin j) : ZOp (E := E) (EZ a b) := by sorry
