-- Prove2me | Theorems.hex_0a.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx6_gamma_succ
-- name    : Formalism.FourierDecayAlt.P.Qx6.gamma_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:38:44.443055+00:00
-- url     : https://prove2.me/theorems/0a201aed-b14f-5938-8903-b5cf22f90901
-- title:
--   Qx6: gamma succ
-- statement:
--   The Qx6 construction uses the gamma succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L649-L652
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L649-L652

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

theorem Formalism.FourierDecayAlt.P.Qx6.gamma_succ (l : Fin r) (n : ℕ) : (fun x : Fin r → ℂ => ((‖x l‖ ^ (n + 1) : ℝ) : ℂ)) =
    fun x => ((‖x l‖ ^ n : ℝ) : ℂ) • ((‖x l‖ ^ 1 : ℝ) : ℂ) := by sorry
