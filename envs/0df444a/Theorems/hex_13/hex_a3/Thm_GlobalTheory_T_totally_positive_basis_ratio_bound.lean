-- Prove2me | Theorems.hex_13.hex_a3.Thm_GlobalTheory_T_totally_positive_basis_ratio_bound
-- name    : GlobalTheory.T.totally_positive_basis_ratio_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:51:04.26964+00:00
-- url     : https://prove2.me/theorems/13a34e30-31fa-5777-a66d-184d1d4671c6
-- title:
--   T: totally positive basis ratio bound
-- statement:
--   The T construction uses the totally positive basis ratio bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyPositiveBasisRatioBoundStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyPositiveBasisRatioBoundStatement.lean#L8-L10

import Mathlib
import Definitions.hex_13.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyPositiveBasisRatioBound
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_4f.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyPositiveBasisRatioBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.totally_positive_basis_ratio_bound : ∀ (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ F), (∀ i, TotPos F (b i)) →
    ∃ R : ℝ, 0 < R ∧ ∀ x : F, (∀ i, 0 < b.repr x i) → ∀ σ τ : F →+* ℝ, σ x ≤ R * τ x := by sorry
