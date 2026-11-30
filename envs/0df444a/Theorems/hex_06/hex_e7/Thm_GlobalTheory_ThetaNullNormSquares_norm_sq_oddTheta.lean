-- Prove2me | Theorems.hex_06.hex_e7.Thm_GlobalTheory_ThetaNullNormSquares_norm_sq_oddTheta
-- name    : GlobalTheory.ThetaNullNormSquares.norm_sq_oddTheta
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:07:38.321865+00:00
-- url     : https://prove2.me/theorems/06e771ba-9639-4d28-b3b1-a390590da934
-- title:
--   Theta Null Norm Squares: norm sq odd Theta
-- statement:
--   The Theta Null Norm Squares construction uses the norm sq odd Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L28-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L28-L50

import Mathlib
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_8c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeanSquareNormalizedThetaTwoTorsion
import Theorems.hex_33.hex_3e.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_JacobiThetaHalfCharacteristic_jacobiTheta__half_18bd3b7df034

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.OddThetaNorm
open scoped BigOperators UpperHalfPlane Real
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ThetaNullNormSquares
open GlobalTheory.IndefiniteRowSideFullHecke.JacobiThetaHalfCharacteristic (thetaChar IsEvenChar IsPeriodLattice NormTheta0 jacobiTheta₂_half)

theorem GlobalTheory.ThetaNullNormSquares.norm_sq_oddTheta (τ : ℍ) (A B : Fin 2) (M K : ℤ) (u : ℂ)
    (hu : u + ((τ : ℂ) + 1) / 2 = (((A : ℕ) : ℂ) * τ + ((B : ℕ) : ℂ)) / 2 + (M * τ + K)) :
    ‖oddTheta τ u‖ ^ 2 * Real.exp (-2 * π * u.im ^ 2 / τ.im) = ‖thetaChar A B 0 τ‖ ^ 2 := by sorry
