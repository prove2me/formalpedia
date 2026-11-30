-- Prove2me | Theorems.hex_14.hex_b6.Thm_Superorthogonal_Auto_sqfct_estimate_of_type_iv_superorthogonal_finite
-- name    : Superorthogonal.Auto.sqfct_estimate_of_type_iv_superorthogonal_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:00:01.445198+00:00
-- url     : https://prove2.me/theorems/14b6e692-4943-4ccd-a859-51e2252a0480
-- title:
--   Auto: sqfct estimate of type iv superorthogonal finite
-- statement:
--   The Auto construction uses the sqfct estimate of type iv superorthogonal finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/MainTheorem.lean#L829-L842
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/MainTheorem.lean#L829-L842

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

theorem Superorthogonal.Auto.sqfct_estimate_of_type_iv_superorthogonal_finite [Finite ι] {f : ι → α → ℂ}
    (hr : 1 ≤ r) (hf : TypeIVSuperorthogonal μ f r) (hsq : MemLp (sqfct f) (2 * r) μ) :
    eLpNorm (∑' j, f j) (2 * r) μ ≤ C r * eLpNorm (sqfct f) (2 * r) μ  := by sorry
