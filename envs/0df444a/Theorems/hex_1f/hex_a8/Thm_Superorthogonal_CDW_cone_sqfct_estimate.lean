-- Prove2me | Theorems.hex_1f.hex_a8.Thm_Superorthogonal_CDW_cone_sqfct_estimate
-- name    : Superorthogonal.CDW.cone_sqfct_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:09:23.634185+00:00
-- url     : https://prove2.me/theorems/1fa826e0-ba3b-5d1c-a9ca-acff1d5581e2
-- title:
--   CDW: cone sqfct estimate
-- statement:
--   Theorem 1.4 of Cushman–Demeter–Wu, arXiv:2609.13105v1.
--
--   **Implementation note:** We include the trivial/vacuous cases `N = 0,1`.
--   We give an explicit absolute constant `C = 46`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Theorems.lean#L48-L53
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Theorems.lean#L48-L53

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Definitions.hex_6b.hex_d9.Def_LeanSuperorthogonality_Theorems
public import Theorems.hex_74.hex_89.Thm_Auto_cone_sqfct_estimate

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
open Superorthogonal.CDW

theorem Superorthogonal.CDW.cone_sqfct_estimate {N : ℕ} {f : Fin N → 𝓢(ℝ^3, ℂ)}
    (hf : ∀ j, support (fourier (f j)) ⊆ conic_sector j) :
    eLpNorm (∑ j, f j) 4 volume ≤
      ENNReal.ofReal (46 * (1 + Real.log N) ^ ((1 : ℝ) / 4)) *
        eLpNorm (sqfct (fun j x ↦ f j x)) 4 volume := by sorry
