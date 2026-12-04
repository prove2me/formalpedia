-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.q_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:25:39.800652+00:00
-- url     : https://prove2.me/submissions/a227201d-dcd8-4174-b1c0-ee3bc593ec70

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
namespace Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
theorem _root_.solution (s : ℂ) (hs : s ≠ 0) : s * conj s * ((‖s‖ ^ (-2 : ℤ) : ℝ) : ℂ) = 1 := by
  have hn : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hs
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rw [zpow_neg, zpow_ofNat]
  field_simp
end Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
