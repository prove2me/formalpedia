-- Prove2me | solution 1 for GlobalTheory.RealPairBound.pair_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:29:47.15382+00:00
-- url     : https://prove2.me/submissions/b278b4f0-0df0-407e-9680-9a0b917fcc2f

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixRealSizeLeRealSymplecticPairingSum
import Theorems.hex_07.hex_4c.Thm_GlobalTheory_RealPairBound_trace_conjT_mul_single
import Theorems.hex_52.hex_2c.Thm_GlobalTheory_RealPairBound_gramAt_det_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
open GlobalTheory GlobalTheory.RealPairBound
namespace GlobalTheory.RealPairBound
theorem _root_.solution (D : D7) (T : HSp D) {ρ : ℕ} (τ : D.what₂.Tau) (X : Matrix (Fin T.rank) (Fin ρ) ℂ)
    (i : Fin T.rank) (j : Fin ρ) (a : ℂ) :
    tauE D τ D.host.xi0 * (Xᴴ * gramAt D T τ * ((gramAt D T τ)⁻¹ * Matrix.single i j a)).trace
      = tauE D τ D.host.xi0 * (star (X i j) * a) := by
  have hu : IsUnit (gramAt D T τ).det := isUnit_iff_ne_zero.2 (gramAt_det_ne D T τ)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gramAt D T τ), Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
    trace_conjT_mul_single]
end GlobalTheory.RealPairBound
