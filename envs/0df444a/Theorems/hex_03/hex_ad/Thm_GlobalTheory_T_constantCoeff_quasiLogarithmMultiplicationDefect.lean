-- Prove2me | Theorems.hex_03.hex_ad.Thm_GlobalTheory_T_constantCoeff_quasiLogarithmMultiplicationDefect
-- name    : GlobalTheory.T.constantCoeff_quasiLogarithmMultiplicationDefect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:56.739882+00:00
-- url     : https://prove2.me/theorems/03addbbc-81fe-5a60-9c3a-aadeea54bd33
-- title:
--   T: constant Coeff quasi Logarithm Multiplication Defect
-- statement:
--   The T construction uses the constant Coeff quasi Logarithm Multiplication Defect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffQuasiLogarithmMultiplicationDefectStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffQuasiLogarithmMultiplicationDefectStatement.lean#L6-L7

import Mathlib
import Definitions.hex_64.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffQuasiLogarithmMultiplicationDefect
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_94.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffQuasiLogarithmMultiplicationDefectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.constantCoeff_quasiLogarithmMultiplicationDefect : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ f : MvPowerSeries (Fin d) Q, QL μ ⊤ f → ∀ n : ℕ, constantCoeff (defect μ n f) = 0 := by sorry
