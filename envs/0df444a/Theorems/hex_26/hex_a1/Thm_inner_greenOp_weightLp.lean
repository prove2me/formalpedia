-- Prove2me | Theorems.hex_26.hex_a1.Thm_inner_greenOp_weightLp
-- name    : inner_greenOp_weightLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:26.295083+00:00
-- url     : https://prove2.me/theorems/26a19c8d-fa80-5e84-add8-7f578e232317
-- title:
--   inner green Op weight Lp: inner green Op weight Lp
-- statement:
--   The inner green Op weight Lp construction uses the inner green Op weight Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8960-L8971
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8960-L8971

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem inner_greenOp_weightLp (hw : WeightOK a A) {ψ : ℂ → ℝ}
    (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    ⟪greenOp hw.meas hw.bound (weightLp hw hψ), weightLp hw hψ⟫_ℝ =
      formB (fun x => a x ^ 2 * ψ x) (fun x => a x ^ 2 * ψ x) := by sorry
