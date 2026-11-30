-- Prove2me | Theorems.hex_00.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_exists_approx_cea71e70ee0d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_exists_approx_cea71e70ee0d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:38.456013+00:00
-- url     : https://prove2.me/theorems/0027cdea-f426-5d19-82c5-84980a2c85c3
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Density exists approx cea71e70ee0d: P2 M Global Theory Companion Theory Hypotheses  Shintani Density exists approx cea71e70ee0d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Density exists approx cea71e70ee0d construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Density exists approx cea71e70ee0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyRealFieldDenseEmbeddings.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyRealFieldDenseEmbeddings.lean#L53-L62

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_bd.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyRealFieldDenseEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Density

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_exists_approx_cea71e70ee0d : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (y : (F →+* ℝ) → ℝ) (ε : ℝ),
    0 < ε → ∃ x : F, ∀ σ : F →+* ℝ, |σ x - y σ| < ε := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Density».«exists_approx» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_exists_approx_cea71e70ee0d
