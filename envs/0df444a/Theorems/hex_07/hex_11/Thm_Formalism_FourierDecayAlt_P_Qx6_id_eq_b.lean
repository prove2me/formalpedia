-- Prove2me | Theorems.hex_07.hex_11.Thm_Formalism_FourierDecayAlt_P_Qx6_id_eq_b
-- name    : Formalism.FourierDecayAlt.P.Qx6.id_eq_b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:59:48.094293+00:00
-- url     : https://prove2.me/theorems/0711d1c7-a1d0-5a5b-a317-d829db482ffd
-- title:
--   Qx6: id eq b
-- statement:
--   The Qx6 construction uses the id eq b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L881-L885
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L881-L885

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable (k) {r : ℕ} (l : Fin r)

theorem Formalism.FourierDecayAlt.P.Qx6.id_eq_b : (id : Fin (mdim k r l.castSucc) → Fin (mdim k r l.castSucc)) =
    bE (e0 k l) (bS (v0 k l) (es0 k l)) ∘ Fin.cast (mdim_eq k l) := by sorry
