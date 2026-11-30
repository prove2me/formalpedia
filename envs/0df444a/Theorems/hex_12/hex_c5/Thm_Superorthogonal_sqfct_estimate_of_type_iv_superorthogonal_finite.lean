-- Prove2me | Theorems.hex_12.hex_c5.Thm_Superorthogonal_sqfct_estimate_of_type_iv_superorthogonal_finite
-- name    : Superorthogonal.sqfct_estimate_of_type_iv_superorthogonal_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:16:07.259724+00:00
-- url     : https://prove2.me/theorems/12c5670b-27e4-5455-818e-660928b58cf4
-- title:
--   Superorthogonal: sqfct estimate of type iv superorthogonal finite
-- statement:
--   Theorem 1 of arXiv:2212.08956 for the special case of finite index sets.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Theorems.lean#L62-L65
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Theorems.lean#L62-L65

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Definitions.hex_6b.hex_d9.Def_LeanSuperorthogonality_Theorems
public import Theorems.hex_14.hex_b6.Thm_Superorthogonal_Auto_sqfct_estimate_of_type_iv_superorthogonal_finite

set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
open Superorthogonal
open MeasureTheory Nat Set Complex SchwartzMap Function FourierTransform
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*}
variable {r : ℕ}
open GPRY

theorem Superorthogonal.sqfct_estimate_of_type_iv_superorthogonal_finite [Finite ι] {f : ι → α → ℂ}
    (hr : 1 ≤ r) (hf : TypeIVSuperorthogonal μ f r) (hsq : MemLp (sqfct f) (2 * r) μ) :
    eLpNorm (∑' j, f j) (2 * r) μ ≤ C r * eLpNorm (sqfct f) (2 * r) μ  := by sorry
