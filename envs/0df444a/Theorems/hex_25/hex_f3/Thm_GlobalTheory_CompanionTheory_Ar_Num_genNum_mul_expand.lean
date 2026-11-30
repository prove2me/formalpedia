-- Prove2me | Theorems.hex_25.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Num_genNum_mul_expand
-- name    : GlobalTheory.CompanionTheory.Ar.Num.genNum_mul_expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:34:39.398724+00:00
-- url     : https://prove2.me/theorems/25f331fd-a312-5082-aeaf-a053ab773198
-- title:
--   Num: gen Num mul expand
-- statement:
--   The Num construction uses the gen Num mul expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenNumProductExpansion.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenNumProductExpansion.lean#L10-L11

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_7c.hex_82.Def_Development_WeilBound_CoreStatements_IdealCycleValues_GenNumMulExpansion
import Definitions.hex_71.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumProductExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.genNum_mul_expand : ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (σ : Type) (V : Ideal (MRing ι F)) (cls : σ → K → ℤ) (H G : MvPolynomial σ ℝ) (Q : List (K → ℤ)), genNum F V cls (H * G) Q = ∑ μ ∈ G.support, G.coeff μ * genNum F V cls H (classList cls μ ++ Q) := by sorry
