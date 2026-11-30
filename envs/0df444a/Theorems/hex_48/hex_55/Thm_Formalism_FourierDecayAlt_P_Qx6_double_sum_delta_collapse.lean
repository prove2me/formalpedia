-- Prove2me | Theorems.hex_48.hex_55.Thm_Formalism_FourierDecayAlt_P_Qx6_double_sum_delta_collapse
-- name    : Formalism.FourierDecayAlt.P.Qx6.double_sum_delta_collapse
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:58:48.679775+00:00
-- url     : https://prove2.me/theorems/4855cf2b-af68-51d4-9ad9-c88bab6870ab
-- title:
--   Qx6: double sum delta collapse
-- statement:
--   The Qx6 construction uses the double sum delta collapse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1780-L1788
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1780-L1788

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

theorem Formalism.FourierDecayAlt.P.Qx6.double_sum_delta_collapse {X : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ} (s : Fin n → Fin n → ℂ) (a b : Fin n)
    (α β : ℂ) (M : Fin n → Fin n → X) :
    (∑ i, ∑ j, (s i j * (if i = a then α else 0) * (if j = b then β else 0)) • M i j) =
      (s a b * α * β) • M a b := by sorry
