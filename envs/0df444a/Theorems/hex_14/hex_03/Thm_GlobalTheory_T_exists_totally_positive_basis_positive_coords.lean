-- Prove2me | Theorems.hex_14.hex_03.Thm_GlobalTheory_T_exists_totally_positive_basis_positive_coords
-- name    : GlobalTheory.T.exists_totally_positive_basis_positive_coords
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:35:02.094707+00:00
-- url     : https://prove2.me/theorems/140393a8-5dc1-5d21-be6b-74c4530db58d
-- title:
--   T: exists totally positive basis positive coords
-- statement:
--   The T construction uses the exists totally positive basis positive coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsTotallyPositiveBasisPositiveCoordsStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsTotallyPositiveBasisPositiveCoordsStatement.lean#L8-L11

import Mathlib
import Definitions.hex_93.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsTotallyPositiveBasisPositiveCoords
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_a5.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsTotallyPositiveBasisPositiveCoordsStatement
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

theorem GlobalTheory.T.exists_totally_positive_basis_positive_coords : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (M : ℝ),
    ∃ (κ : Type) (_ : Fintype κ) (b : Module.Basis κ ℚ F), (∀ i, TotPos F (b i)) ∧
      ∀ x : F, TotPos F x → (∀ σ τ : F →+* ℝ, σ x ≤ M * τ x) → ∀ i, 0 < b.repr x i := by sorry
