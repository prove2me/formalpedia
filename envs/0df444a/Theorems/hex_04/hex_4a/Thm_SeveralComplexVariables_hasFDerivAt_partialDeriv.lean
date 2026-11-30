-- Prove2me | Theorems.hex_04.hex_4a.Thm_SeveralComplexVariables_hasFDerivAt_partialDeriv
-- name    : SeveralComplexVariables.hasFDerivAt_partialDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:51.129699+00:00
-- url     : https://prove2.me/theorems/044a4147-8129-4d80-b6bf-2bce4e74fda0
-- title:
--   Several Complex Variables: has FDeriv At partial Deriv
-- statement:
--   Differentiate a coordinate derivative by composing the second Fréchet derivative
--   with evaluation on its coordinate vector.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L109-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L109-L118

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]

theorem SeveralComplexVariables.hasFDerivAt_partialDeriv {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) {z : ι → ℂ} (hz : z ∈ U) (i : ι) :
    HasFDerivAt (partialDeriv i f)
      ((ContinuousLinearMap.apply ℂ F (Pi.single i 1)).comp
        (fderiv ℂ (fderiv ℂ f) z)) z := by sorry
