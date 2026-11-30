-- Prove2me | solution 1 for angCoeff_isBesselSol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:37.886134+00:00
-- url     : https://prove2.me/submissions/775bc035-a1cf-40a5-9c22-223de46ba079

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_0e.hex_69.Thm_angCoeff_hasDerivAt
public import Theorems.hex_e2.hex_06.Thm_angCoeffD_hasDerivAt
public import Theorems.hex_44.hex_5f.Thm_angCoeffD2_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) (n : ℤ) :
    IsBesselSol k n R (angCoeff ψ n) (angCoeffD ψ n) := fun _ hρ =>
  ⟨angCoeff_hasDerivAt hψ n hρ, angCoeffD2_eq hψ n hρ ▸ angCoeffD_hasDerivAt hψ n hρ⟩
