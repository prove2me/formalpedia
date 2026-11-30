-- Prove2me | Theorems.hex_02.hex_65.Thm_GroundTheory_Global_Elliptic_ellEval_indep
-- name    : GroundTheory.Global.Elliptic.ellEval_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:45:22.903331+00:00
-- url     : https://prove2.me/theorems/026546bc-056e-5d99-9cb7-e7359f179879
-- title:
--   Elliptic: ell Eval indep
-- statement:
--   The Elliptic construction uses the ell Eval indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicIndependent.lean#L100-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicIndependent.lean#L100-L203

import Mathlib
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
import Definitions.hex_51.hex_e6.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic

theorem GroundTheory.Global.Elliptic.ellEval_indep (L : PeriodPair) (p : (weierstrassCurve L).toAffine.FunctionField[X])
    (hp : p ≠ 0) :
    (p.map (ellEval L).toRingHom).eval (germ fun z ↦ ℘[L] ((Real.sqrt 2 : ℂ) * z + 0)) ≠ 0 := by sorry
