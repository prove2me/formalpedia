-- Prove2me | Theorems.hex_41.hex_6d.Thm_GlobalTheory_ThetaNullNormSquares_existsUnique_char
-- name    : GlobalTheory.ThetaNullNormSquares.existsUnique_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:01:11.012481+00:00
-- url     : https://prove2.me/theorems/416d6bd5-cb11-50ee-9414-886b45dd804c
-- title:
--   Theta Null Norm Squares: exists Unique char
-- statement:
--   The Theta Null Norm Squares construction uses the exists Unique char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L182-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeanSquareNormalizedThetaTwoTorsion.lean#L182-L204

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

theorem GlobalTheory.ThetaNullNormSquares.existsUnique_char (m n : ℤ) (hnot : ¬ (Even m ∧ Even n)) :
    ∃! c : Fin 2 × Fin 2, IsEvenChar c.1 c.2 ∧
      Even (m + ((c.1 : ℕ) : ℤ) - 1) ∧ Even (n + ((c.2 : ℕ) : ℤ) - 1) := by sorry
