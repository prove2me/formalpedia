-- Prove2me | Theorems.hex_12.hex_e6.Thm_P2M_GlobalTheory_ThetaNullNormSquares_jacobiTheta__eq_zero_iff_1d25389fb598
-- name    : P2M_GlobalTheory_ThetaNullNormSquares_jacobiTheta__eq_zero_iff_1d25389fb598
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:39.209135+00:00
-- url     : https://prove2.me/theorems/12e6fbf6-7f9f-501f-a5c8-4c63b5730de8
-- title:
--   P2 M Global Theory Theta Null Norm Squares jacobi Theta  eq zero iff 1d25389fb598: P2 M Global Theory Theta Null Norm Squares jacobi Theta  eq zero iff 1d25389fb598
-- statement:
--   The P2 M Global Theory Theta Null Norm Squares jacobi Theta  eq zero iff 1d25389fb598 construction uses the P2 M Global Theory Theta Null Norm Squares jacobi Theta  eq zero iff 1d25389fb598 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L88-L101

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

theorem P2M_GlobalTheory_ThetaNullNormSquares_jacobiTheta__eq_zero_iff_1d25389fb598 (w : ℂ) :
    jacobiTheta₂ (w + ((τ : ℂ) + 1) / 2) τ = 0 ↔ a * w ∈ Λ := by sorry

alias «GlobalTheory».«ThetaNullNormSquares».«jacobiTheta₂_eq_zero_iff» := P2M_GlobalTheory_ThetaNullNormSquares_jacobiTheta__eq_zero_iff_1d25389fb598
