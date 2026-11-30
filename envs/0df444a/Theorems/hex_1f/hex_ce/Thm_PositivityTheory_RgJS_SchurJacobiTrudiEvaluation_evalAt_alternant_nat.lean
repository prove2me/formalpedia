-- Prove2me | Theorems.hex_1f.hex_ce.Thm_PositivityTheory_RgJS_SchurJacobiTrudiEvaluation_evalAt_alternant_nat
-- name    : PositivityTheory.RgJS.SchurJacobiTrudiEvaluation.evalAt_alternant_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:34:04.57923+00:00
-- url     : https://prove2.me/theorems/1fce3c27-a2e0-5018-9510-1cc154113f6c
-- title:
--   Schur Jacobi Trudi Evaluation: eval At alternant nat
-- statement:
--   The Schur Jacobi Trudi Evaluation construction uses the eval At alternant nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L48-L58

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_b8.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_AlternantEvaluation_SchurJacobiTrudiOfAlternating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical AddMonoidAlgebra
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.SchurJacobiTrudiEvaluation
variable {m : ℕ}

theorem PositivityTheory.RgJS.SchurJacobiTrudiEvaluation.evalAt_alternant_nat (z : Fin m → ℂˣ) (μ : Fin m → ℕ) :
    evalAt z (alternant fun i => (μ i : ℤ)) = altN (fun i => (z i : ℂ)) μ := by sorry
