-- Prove2me | solution 3 for GlobalTheory.ThLoc.LocPull.slice_pow4E
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:19:29.533856+00:00
-- url     : https://prove2.me/submissions/059045fd-91c0-4c6d-8f5c-8f5ee21c84b6

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_ab.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationTransportIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
noncomputable section
open scoped BigOperators ComplexConjugate
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.LocPull
open Formalism.L2.Th1.H (blk4 pow4 slice imgLat tens4 kernel4)
variable {n : Type} [Fintype n] [DecidableEq n]
theorem solution (φ : (n → ℂ) ≃ₗ[ℂ] (n → ℂ)) (a : Fin 4) (z : Fin 4 × n → ℂ) :
    slice a (diagonalPowFourEquiv φ z) = φ (slice a z) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold slice; try unfold diagonalPowFourEquiv; first | rfl | omega | ring | norm_num | simp_all | grind)
