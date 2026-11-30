-- Prove2me | Theorems.hex_0c.hex_ba.Thm_GlobalTheory_CompanionTheory_JLiftDP_preDP_comp_add
-- name    : GlobalTheory.CompanionTheory.JLiftDP.preDP_comp_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:39.7945+00:00
-- url     : https://prove2.me/theorems/0cbae493-edac-470b-8895-6adbbb2dba93
-- title:
--   JLift DP: pre DP comp add
-- statement:
--   The JLift DP construction uses the pre DP comp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDpOfCompOnGens.lean#L27-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDpOfCompOnGens.lean#L27-L156

import Mathlib
import Definitions.hex_b4.hex_7a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIdealLifts_NilpotentDividedPowerTrivial
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Definitions.hex_a9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowerEvalTwoVarsRingHom
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PositivityTheory.JLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JLiftDP
open MvPolynomial Finset

theorem GlobalTheory.CompanionTheory.JLiftDP.preDP_comp_add {B : Type} [CommRing B] {J : Ideal B} {γ : ℕ → B → B} (h : IsPreDP J γ)
    {x y : B} (hx : x ∈ J) (hy : y ∈ J)
    (Px : ∀ m n : ℕ, n ≠ 0 → γ m (γ n x) = (m.uniformBell n : B) * γ (m * n) x)
    (Py : ∀ m n : ℕ, n ≠ 0 → γ m (γ n y) = (m.uniformBell n : B) * γ (m * n) y)
    (m n : ℕ) (hn : n ≠ 0) : γ m (γ n (x + y)) = (m.uniformBell n : B) * γ (m * n) (x + y) := by sorry
