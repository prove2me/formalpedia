-- Prove2me | Theorems.hex_3b.hex_67.Thm_Formalism_FourierDecayAlt_P_G5_joinU_surjective
-- name    : Formalism.FourierDecayAlt.P.G5.joinU_surjective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:00:13.287722+00:00
-- url     : https://prove2.me/theorems/3b67ee39-1e35-40c2-b374-029ffbb4ba66
-- title:
--   G5: join U surjective
-- statement:
--   The G5 construction uses the join U surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContinuousInvUpper.lean#L253-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContinuousInvUpper.lean#L253-L259

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G5
open Formalism.FourierDecayAlt.G

theorem Formalism.FourierDecayAlt.P.G5.joinU_surjective (n : ℕ) : Function.Surjective (joinU : (UT n → ℂ) × (Fin n → ℂ) → UT (n + 1) → ℂ) := by sorry
