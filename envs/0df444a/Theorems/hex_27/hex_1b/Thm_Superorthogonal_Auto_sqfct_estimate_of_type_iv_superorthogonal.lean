-- Prove2me | Theorems.hex_27.hex_1b.Thm_Superorthogonal_Auto_sqfct_estimate_of_type_iv_superorthogonal
-- name    : Superorthogonal.Auto.sqfct_estimate_of_type_iv_superorthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:15:50.755942+00:00
-- url     : https://prove2.me/theorems/271b52f6-4fdf-5d4f-a720-e87218e4b7cd
-- title:
--   Auto: sqfct estimate of type iv superorthogonal
-- statement:
--   The Auto construction uses the sqfct estimate of type iv superorthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/MainTheorem.lean#L1183-L1235
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/MainTheorem.lean#L1183-L1235

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
open Superorthogonal
open MeasureTheory Nat Set
open GPRY
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*}
variable {r : ℕ}
open Superorthogonal.Auto

theorem Superorthogonal.Auto.sqfct_estimate_of_type_iv_superorthogonal [Countable ι]
    [Fact (1 ≤ (2 * (r : ENNReal)))] (hr : 1 ≤ r)
    {f : ι → Lp ℂ (2 * r) μ} (hf : TypeIVSuperorthogonal μ (fun i ↦ f i) r)
    (hsum : ∀ᵐ x ∂μ, Summable fun j ↦ ‖f j x‖ ^ 2)
    (hsq : MemLp (sqfct <| fun i ↦ f i) (2 * r) μ) :
    Summable f ∧ ENNReal.ofReal ‖∑' j, f j‖ ≤ C r * eLpNorm (sqfct <| fun i ↦ f i) (2 * r) μ  := by sorry
