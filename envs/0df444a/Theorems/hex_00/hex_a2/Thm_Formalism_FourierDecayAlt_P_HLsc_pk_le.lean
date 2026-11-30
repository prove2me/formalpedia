-- Prove2me | Theorems.hex_00.hex_a2.Thm_Formalism_FourierDecayAlt_P_HLsc_pk_le
-- name    : Formalism.FourierDecayAlt.P.HLsc.pk_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:09:16.893375+00:00
-- url     : https://prove2.me/theorems/00a2a46f-b984-47c0-87b8-46436ba15d36
-- title:
--   HLsc: pk le
-- statement:
--   The HLsc construction uses the pk le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HerglotzLowerSemicontinuous.lean#L304-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HerglotzLowerSemicontinuous.lean#L304-L309

import Definitions.hex_ff.hex_e7.Def_Formalism_HermitianCurvature_StatementE
import Definitions.hex_8f.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Herglotz
import Definitions.hex_33.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerglotzLowerSemicontinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HLsc
open Real Filter Topology Finset MeasureTheory Formalism.FourierDecayAlt.P.Herglotz
variable {d : ℕ}

theorem Formalism.FourierDecayAlt.P.HLsc.pk_le (y : Fin d → ℝ) : pk y ≤ 4 ^ d := by sorry
