-- Prove2me | solution 1 for GlobalTheory.ExpKernel.fderiv_apply_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:18:40.233556+00:00
-- url     : https://prove2.me/submissions/8bb0e706-819c-44aa-b19c-f15dc337509c

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_1d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDerivAt0CompLinear
import Definitions.hex_ca.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismDescendsToAlgebraic
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_5f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFibreExponentialKernelFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.ExpKernel
theorem _root_.solution {g : ℕ} (h : (Fin g → ℂ) → ℂ) (w : Fin g → ℂ) (hc : ∀ t : ℂ, h (t • w) = h 0) :
    fderiv ℂ h 0 w = 0 := by
  by_cases hd : DifferentiableAt ℂ h 0
  · have h1 : HasDerivAt (fun t : ℂ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).smul_const w
    have hl : HasDerivAt (fun t : ℂ => h (t • w)) (fderiv ℂ h 0 w) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ) hd.hasFDerivAt h1 (by simp)
    have hc' : (fun t : ℂ => h (t • w)) = fun _ => h 0 := funext hc
    rw [hc'] at hl
    exact hl.unique (hasDerivAt_const (0:ℂ) (h 0))
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
