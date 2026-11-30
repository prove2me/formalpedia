-- Prove2me | Theorems.hex_2e.hex_2d.Thm_Formalism_FourierDecayAlt_P_Ux5_nat_mul_factorial_bound
-- name    : Formalism.FourierDecayAlt.P.Ux5.nat_mul_factorial_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T16:29:39.464732+00:00
-- url     : https://prove2.me/theorems/2e2d5b4f-a8ac-4f96-8ea9-cdeb674365d6
-- title:
--   Ux5: nat mul factorial bound
-- statement:
--   The Ux5 construction uses the nat mul factorial bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Block3MulBlocks.lean#L270-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Block3MulBlocks.lean#L270-L278

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_a1.hex_7a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetNormLe
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.QuantumDeterminants
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux5

theorem Formalism.FourierDecayAlt.P.Ux5.nat_mul_factorial_bound (p : ℕ) {m x : ℝ} (_hm : 0 ≤ m) (hx : 0 < x) :
    (p : ℝ) * (m * ((p - 1).factorial * m ^ (p - 1) / x)) ≤ (p.factorial : ℝ) / x * m ^ p := by sorry
