-- Prove2me | Theorems.hex_41.hex_68.Thm_Formalism_L2_SG_IntegralApproximation_factor_bounds
-- name    : Formalism.L2.SG.IntegralApproximation.factor_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:59:47.675154+00:00
-- url     : https://prove2.me/theorems/41688a36-d053-5901-9f55-8f1acf1ef994
-- title:
--   Integral Approximation: factor bounds
-- statement:
--   The Integral Approximation construction uses the factor bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L154-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L154-L169

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IntegralApproximation

theorem Formalism.L2.SG.IntegralApproximation.factor_bounds {t : ℝ} (ht : |t| ≤ 1 / 2) :
    Real.exp (-(2 * |t|)) ≤ 1 - t ∧ 1 - t ≤ Real.exp (2 * |t|) := by sorry
