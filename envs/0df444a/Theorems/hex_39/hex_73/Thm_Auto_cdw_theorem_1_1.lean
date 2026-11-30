-- Prove2me | Theorems.hex_39.hex_73.Thm_Auto_cdw_theorem_1_1
-- name    : Auto.cdw_theorem_1_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:09:49.256948+00:00
-- url     : https://prove2.me/theorems/39739404-b44c-5a23-9c7d-cc438d4b077c
-- title:
--   Auto: cdw theorem 1 1
-- statement:
--   **Theorem 1.1 of Cushman-Demeter-Wu.** Under the ordered superorthogonality hypothesis
--   (1.2) for quadruples, the `L^4` reverse square function estimate holds with the loss
--   `C (1 + log N)^2`; the absolute constant `C = 33` is explicit.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2699-L2713
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2699-L2713

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.cdw_theorem_1_1 {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) :
    nrm4 μ (fun x ↦ ∑ n, f n x) ≤ 33 * (1 + Real.log N) ^ 2 * nrmS μ f := by sorry
