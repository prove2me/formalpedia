-- Prove2me | Theorems.hex_0a.hex_85.Thm_GlobalTheory_ThetaNullNormSquares_thetaChar_eq_zero_iff
-- name    : GlobalTheory.ThetaNullNormSquares.thetaChar_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:00:36.053319+00:00
-- url     : https://prove2.me/theorems/0a85f10d-52c2-5e8b-b763-c4ca660794d0
-- title:
--   Theta Null Norm Squares: theta Char eq zero iff
-- statement:
--   The Theta Null Norm Squares construction uses the theta Char eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L163-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L163-L178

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
variable {Λ : AddSubgroup ℂ} {a : ℂ} {τ : ℍ} (ha : a ≠ 0)
  (h : ∀ x, x ∈ Λ ↔ ∃ m n : ℤ, a * (m * (τ : ℂ) + n) = x)
include ha h

theorem GlobalTheory.ThetaNullNormSquares.thetaChar_eq_zero_iff (A B : Fin 2) (m n : ℤ) :
    thetaChar A B ((m * (τ : ℂ) + n) / 2) τ = 0 ↔
      Even (m + ((A : ℕ) : ℤ) - 1) ∧ Even (n + ((B : ℕ) : ℤ) - 1) := by sorry
