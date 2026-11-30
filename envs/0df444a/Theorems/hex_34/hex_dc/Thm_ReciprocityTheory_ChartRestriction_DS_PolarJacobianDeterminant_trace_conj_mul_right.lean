-- Prove2me | Theorems.hex_34.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_trace_conj_mul_right
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.trace_conj_mul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:56:02.983051+00:00
-- url     : https://prove2.me/theorems/34dcc3fe-17a9-592e-9d68-2450e1745247
-- title:
--   Polar Jacobian Determinant: trace conj mul right
-- statement:
--   The Polar Jacobian Determinant construction uses the trace conj mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L69-L74

import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.trace_conj_mul_right (U S Z : Matrix (Fin n) (Fin n) ℂ) :
    trace ((U * S * Uᴴ)ᴴ * Z) = trace (Sᴴ * (Uᴴ * Z * U)) := by sorry
