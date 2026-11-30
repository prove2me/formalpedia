-- Prove2me | Theorems.hex_19.hex_f9.Thm_lipschitzWith_mul_left
-- name    : lipschitzWith_mul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:55:43.138534+00:00
-- url     : https://prove2.me/theorems/19f99763-03d1-4b1d-8d39-d2ac16742078
-- title:
--   lipschitz With mul left: lipschitz With mul left
-- statement:
--   The lipschitz With mul left construction uses the lipschitz With mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L607-L612
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L607-L612

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem lipschitzWith_mul_left {M : ℝ} {c : 𝔸} (hc : ‖c‖ ≤ M) :
    LipschitzWith M.toNNReal (fun x : 𝔸 => c * x) := by sorry
