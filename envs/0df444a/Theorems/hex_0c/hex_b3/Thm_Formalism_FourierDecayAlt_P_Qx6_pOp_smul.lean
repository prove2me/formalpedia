-- Prove2me | Theorems.hex_0c.hex_b3.Thm_Formalism_FourierDecayAlt_P_Qx6_pOp_smul
-- name    : Formalism.FourierDecayAlt.P.Qx6.pOp_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:20:27.137375+00:00
-- url     : https://prove2.me/theorems/0cb337ed-66d2-4d47-8527-029243c5bec9
-- title:
--   Qx6: p Op smul
-- statement:
--   The Qx6 construction uses the p Op smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L514-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L514-L519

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.Qx6.pOp_smul (l : Fin r) {a : (Fin r → ℂ) → ℂ} {f : (Fin r → ℂ) → E} {c : Fin r → ℂ} (hc : c ∈ OmX r)
    (ha : DifferentiableAt ℝ a c) (hf : DifferentiableAt ℝ f c) :
    pOp l (fun x => a x • f x) c = a c • pOp l f c + pOp l a c • f c := by sorry
