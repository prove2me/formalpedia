-- Prove2me | solution 1 for GlobalTheory.ThLoc.LocPull.slice_pow4E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:40.269757+00:00
-- url     : https://prove2.me/submissions/0c8bb1d5-cb2e-4de0-baa8-9ffbfdd30175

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
namespace GlobalTheory.ThLoc.LocPull
theorem _root_.solution (φ : (n → ℂ) ≃ₗ[ℂ] (n → ℂ)) (a : Fin 4) (z : Fin 4 × n → ℂ) :
    slice a (diagonalPowFourEquiv φ z) = φ (slice a z) := rfl
end GlobalTheory.ThLoc.LocPull
