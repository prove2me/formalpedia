-- Prove2me | Theorems.hex_3f.hex_98.Thm_SeveralComplexVariables_partialDeriv_congr
-- name    : SeveralComplexVariables.partialDeriv_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:57.386896+00:00
-- url     : https://prove2.me/theorems/3f986237-5454-5ee0-a21a-2271dd628e87
-- title:
--   Several Complex Variables: partial Deriv congr
-- statement:
--   A coordinate derivative only depends on the germ of the function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L49-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L49-L54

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

theorem SeveralComplexVariables.partialDeriv_congr {f g : (ι → ℂ) → F} {z : ι → ℂ}
    (hfg : f =ᶠ[𝓝 z] g) (i : ι) : partialDeriv i f z = partialDeriv i g z := by sorry
