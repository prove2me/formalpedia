-- Prove2me | Theorems.hex_0e.hex_ba.Thm_GlobalTheory_LambdaValuationPowers_pieceT_unitSet_muModel_smoothedSb
-- name    : GlobalTheory.LambdaValuationPowers.pieceT_unitSet_muModel_smoothedSb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:50.828199+00:00
-- url     : https://prove2.me/theorems/0eba50b5-bbdc-518c-a9da-ead13d69edd1
-- title:
--   Lambda Valuation Powers: piece T unit Set mu Model smoothed Sb
-- statement:
--   The Lambda Valuation Powers construction uses the piece T unit Set mu Model smoothed Sb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceTUnitSetMuModelSmoothedSb.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceTUnitSetMuModelSmoothedSb.lean#L10-L26

import Mathlib
import Definitions.hex_27.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_36.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceTUnitSetEqFourPieceTRaw
import Definitions.hex_b9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitPieceMuEq
import Definitions.hex_96.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceTUnitSetMuModelSmoothedSb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.LambdaValuationPowers

theorem GlobalTheory.LambdaValuationPowers.pieceT_unitSet_muModel_smoothedSb : ∀ (p : ℕ) [Fact p.Prime] (N m k : ℕ) (K : Type) [Field K] [CharZero K] (ψ : DirichletCharacter K (p ^ m)) (c d a b t : ℤ) (ζ : K), p ≠ 2 → IsPrimitiveRoot ζ (N * p ^ m) → 0 < N → ¬ p ∣ N → 1 ≤ m → 3 ≤ k → ψ.IsPrimitive → ¬ (p : ℤ) ∣ c → ¬ (p : ℤ) ∣ d → (p : ℤ) ^ m * t ≡ 1 [ZMOD N] → Integral (p ^ m) (pieceT N p m m k ψ c d (a * t, 0) (b * t, 0) ζ (unitSet p m)) ∧ ∀ r : ℕ, toQ (p ^ m) (pieceT N p m m k ψ c d (a * t, 0) (b * t, 0) ζ (unitSet p m)) r = -((p : K) ^ (-(m : ℤ))) * gaussS p m ψ (ζ ^ N) * ψ⁻¹ (N : ZMod (p ^ m)) * (N : K) ^ ((2 : ℤ) - k) * up (p ^ m) (GlobalTheory.LambdaValuationPowers.coPtSb N p m k ψ c d a b) r := by sorry
