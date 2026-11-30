-- Prove2me | Theorems.hex_36.hex_8d.Thm_FD1D_FiniteLaw_mass_product
-- name    : FD1D.FiniteLaw.mass_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:51.158645+00:00
-- url     : https://prove2.me/theorems/368d99bc-864d-4a9e-97f4-5d680c418356
-- title:
--   Finite Law: mass product
-- statement:
--   The Finite Law construction uses the mass product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L39-L41
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L39-L41

import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

theorem FD1D.FiniteLaw.mass_product (μ : FiniteLaw α) (ν : FiniteLaw β) (x : α) (y : β) :
    (μ.product ν).mass (x, y) = μ.mass x * ν.mass y := by sorry

attribute [defeq] FD1D.FiniteLaw.mass_product
