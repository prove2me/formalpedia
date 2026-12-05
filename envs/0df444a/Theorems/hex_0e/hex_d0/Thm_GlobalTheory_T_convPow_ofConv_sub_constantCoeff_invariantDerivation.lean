-- Prove2me | Theorems.hex_0e.hex_d0.Thm_GlobalTheory_T_convPow_ofConv_sub_constantCoeff_invariantDerivation
-- name    : GlobalTheory.T.convPow_ofConv_sub_constantCoeff_invariantDerivation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:25:33.350576+00:00
-- url     : https://prove2.me/theorems/0ed0451f-93b6-5ee6-9bde-ec44fca26f90
-- title:
--   T: conv Pow of Conv sub constant Coeff invariant Derivation
-- statement:
--   The T construction uses the conv Pow of Conv sub constant Coeff invariant Derivation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvPowOfConvSubConstantCoeffInvariantDerivationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvPowOfConvSubConstantCoeffInvariantDerivationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_38.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowOfConvSubConstantCoeffInvariantDerivation
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_c6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowOfConvSubConstantCoeffInvariantDerivationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.convPow_ofConv_sub_constantCoeff_invariantDerivation : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n : ℕ) (m : Ideal O), (p : O) ∈ m → ∀ (u : Fin d → O) (φ : G.dual.A n), (∀ F, φ (c.ev n F) - ∑ i, u i * lin F i ∈ m) → ∀ (k : ℕ) (F : MvPowerSeries (Fin d) O), (φ ^ k) (c.ev n F) - constantCoeff ((invDer c.μ u)^[k] F) ∈ m := by sorry
