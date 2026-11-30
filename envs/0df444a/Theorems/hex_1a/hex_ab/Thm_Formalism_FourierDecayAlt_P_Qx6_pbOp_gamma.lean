-- Prove2me | Theorems.hex_1a.hex_ab.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_gamma
-- name    : Formalism.FourierDecayAlt.P.Qx6.pbOp_gamma
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:37:06.031159+00:00
-- url     : https://prove2.me/theorems/1aab510a-87d6-4e0a-9ded-dd35f1c04669
-- title:
--   Qx6: pb Op gamma
-- statement:
--   The Qx6 construction uses the pb Op gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L663-L670
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L663-L670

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

theorem Formalism.FourierDecayAlt.P.Qx6.pbOp_gamma (l : Fin r) {c : Fin r → ℂ} (hc : c ∈ OmX r) : ∀ n : ℕ,
    pbOp l (fun x : Fin r → ℂ => ((‖x l‖ ^ n : ℝ) : ℂ)) c = ((n : ℂ) / 2) * ((‖c l‖ ^ n : ℝ) : ℂ)
  := by sorry
