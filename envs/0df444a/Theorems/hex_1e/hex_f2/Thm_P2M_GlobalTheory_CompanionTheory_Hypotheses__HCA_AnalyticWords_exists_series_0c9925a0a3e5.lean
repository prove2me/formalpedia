-- Prove2me | Theorems.hex_1e.hex_f2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_exists_series_0c9925a0a3e5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_exists_series_0c9925a0a3e5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:54:07.862107+00:00
-- url     : https://prove2.me/theorems/1ef2dc70-87c5-5750-a7f5-405ca4125871
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words exists series 0c9925a0a3e5: P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words exists series 0c9925a0a3e5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words exists series 0c9925a0a3e5 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words exists series 0c9925a0a3e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L168-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L168-L233

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeriesStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Definitions.hex_54.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticOnUJOfWordBound
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff NNReal ENNReal
open Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Jε" => ReciprocityTheory.ChartRestriction.DS.Jm
variable {ε : Fin n → Bool} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_exists_series_0c9925a0a3e5 [CompleteSpace H] (hrep : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) π)
    (hc : ∀ v, ContinuousOn (fun g => π g v) (UJset ε)) {v : H} (hs : IsSmoothVec (UJset ε) π v)
    (hw : WordBound (UJset ε) π v) :
    ∃ Φ : (Fin n → Fin n → ℂ) → H, AnalyticAt ℝ Φ 0 ∧
      ∀ᶠ Y in 𝓝 (0 : Fin n → Fin n → ℂ), ReciprocityTheory.ChartRestriction.DS.inG ε (Matrix.of Y) →
        Φ Y = π (NormedSpace.exp (Matrix.of Y)) v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«AnalyticWords».«exists_series» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_exists_series_0c9925a0a3e5
