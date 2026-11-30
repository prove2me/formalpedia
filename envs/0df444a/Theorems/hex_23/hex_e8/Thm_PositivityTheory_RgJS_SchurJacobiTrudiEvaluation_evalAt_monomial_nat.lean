-- Prove2me | Theorems.hex_23.hex_e8.Thm_PositivityTheory_RgJS_SchurJacobiTrudiEvaluation_evalAt_monomial_nat
-- name    : PositivityTheory.RgJS.SchurJacobiTrudiEvaluation.evalAt_monomial_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:33:56.079209+00:00
-- url     : https://prove2.me/theorems/23e8fb11-efb1-5259-a2e8-99c39ba5dbad
-- title:
--   Schur Jacobi Trudi Evaluation: eval At monomial nat
-- statement:
--   The Schur Jacobi Trudi Evaluation construction uses the eval At monomial nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L24-L27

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

theorem PositivityTheory.RgJS.SchurJacobiTrudiEvaluation.evalAt_monomial_nat (z : Fin m → ℂˣ) (k : Fin m → ℕ) :
    evalAt z (monomial (fun i => (k i : ℤ))) = ∏ i, (z i : ℂ) ^ k i := by sorry
