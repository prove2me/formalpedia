-- Prove2me | Theorems.hex_12.hex_df.Thm_Superorthogonal_pointwise_estimate
-- name    : Superorthogonal.pointwise_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:16:09.341695+00:00
-- url     : https://prove2.me/theorems/12df7718-4509-5e77-9a12-7abc1a8598d2
-- title:
--   Superorthogonal: pointwise estimate
-- statement:
--   Proposition 2 from arXiv:2212.08956.
--   This is the key pointwise estimate used in the proof of the main theorem.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Theorems.lean#L81-L84
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Theorems.lean#L81-L84

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Definitions.hex_6b.hex_d9.Def_LeanSuperorthogonality_Theorems
public import Theorems.hex_ce.hex_14.Thm_Superorthogonal_Auto_pointwise_estimate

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
variable [Countable ι]
variable {k : ℕ}

theorem Superorthogonal.pointwise_estimate (hk : 2 ≤ k) (a : Fin k → ι → ℂ) (ha : ∀ i, Summable (fun j ↦ ‖a i j‖)) :
    ‖Q a - ∏ i, s (a i)‖ₑ ≤
      (((k)! - 1 : ENNReal) * (B hk a) ^ 2 * (max (A hk a) (B hk a)) ^ (k - 2)) := by sorry
