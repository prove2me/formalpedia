-- Prove2me | Theorems.hex_2d.hex_fa.Thm_FD1D_FiniteLaw_toPMF_apply
-- name    : FD1D.FiniteLaw.toPMF_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:33:21.535712+00:00
-- url     : https://prove2.me/theorems/2dfa7c6a-4ac2-449f-97a5-ac7a6171bf5a
-- title:
--   Finite Law: to PMF apply
-- statement:
--   The Finite Law construction uses the to PMF apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L34-L36
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L34-L36

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.FiniteLaw
variable {α β Ω : Type*} [Fintype α]

theorem FD1D.FiniteLaw.toPMF_apply (μ : FiniteLaw α) (x : α) :
    μ.toPMF x = ENNReal.ofReal (μ.mass x) := by sorry

attribute [defeq] FD1D.FiniteLaw.toPMF_apply
