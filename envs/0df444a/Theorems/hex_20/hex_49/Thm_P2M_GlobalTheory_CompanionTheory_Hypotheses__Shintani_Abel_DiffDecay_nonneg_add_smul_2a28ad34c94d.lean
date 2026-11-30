-- Prove2me | Theorems.hex_20.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_nonneg_add_smul_2a28ad34c94d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_nonneg_add_smul_2a28ad34c94d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:31.111746+00:00
-- url     : https://prove2.me/theorems/20494a0e-a601-5330-98fe-af35a0367d6e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay nonneg add smul 2a28ad34c94d: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay nonneg add smul 2a28ad34
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay nonneg add smul 2a28ad34c94d construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay nonneg add smul 2a28ad34c94d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniValuesNegativeIntegersRational.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniValuesNegativeIntegersRational.lean#L39-L46

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_0b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDerivativeGrowthBoundStatement
import Definitions.hex_c3.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesRealDerivativeFormulaStatement
import Definitions.hex_cd.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniValuesNegativeIntegersRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DiffDecay

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_nonneg_add_smul_2a28ad34c94d {r : ℕ} {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) (c : Fin r) {τ : ℝ} (hτ : 0 ≤ τ) (k : Fin r) :
    0 ≤ (x + τ • (Pi.single c 1 : Fin r → ℝ)) k := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DiffDecay».«nonneg_add_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_nonneg_add_smul_2a28ad34c94d
