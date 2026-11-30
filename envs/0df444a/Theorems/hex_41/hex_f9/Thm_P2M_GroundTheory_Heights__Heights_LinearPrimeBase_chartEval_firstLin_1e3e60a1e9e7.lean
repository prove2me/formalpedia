-- Prove2me | Theorems.hex_41.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_firstLin_1e3e60a1e9e7
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_firstLin_1e3e60a1e9e7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:19.188995+00:00
-- url     : https://prove2.me/theorems/41f91f11-a7ac-545a-8865-b91df3f536cf
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval first Lin 1e3e60a1e9e7: P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval first Lin 1e3e60a1e9e7
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval first Lin 1e3e60a1e9e7 construction uses the P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval first Lin 1e3e60a1e9e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L31-L33

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeBase
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_firstLin_1e3e60a1e9e7 (α : T → k) (M : T → Fin 1 → k) (a b : k) (n : T → ℤ) :
    chartEval α M a b (firstLin n) = (∑ t, n t • α t) * a⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeBase».«chartEval_firstLin» := P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_firstLin_1e3e60a1e9e7
