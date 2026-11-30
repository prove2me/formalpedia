-- Prove2me | Theorems.hex_25.hex_77.Thm_GlobalTheory_JR_LinDesc_exists_cutoff_torus
-- name    : GlobalTheory.JR.LinDesc.exists_cutoff_torus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:51.870483+00:00
-- url     : https://prove2.me/theorems/25776be8-a15f-5669-a2f1-a4b1146a02dc
-- title:
--   Lin Desc: exists cutoff torus
-- statement:
--   The Lin Desc construction uses the exists cutoff torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCutoffFunctionTorusGL.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCutoffFunctionTorusGL.lean#L24-L41

import Mathlib
import Definitions.hex_8b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftMulTau
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocallyConstantCutoffClosedEmbeddingStatement
import Definitions.hex_50.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatesSeparableMatrixCompactModCentralizerStatement
import Definitions.hex_6b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleUnitsHaarMeasureDivAbsIsHaarMeasureStatement
import Definitions.hex_ce.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClosedEmbeddingLeftMulMatrixPowerBasisUnitsHomStatement
import Definitions.hex_75.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitLeftMulMatrixOfCommuteCompanionStatement
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyCompanionMatrixEtaleGeneratorSeparableStatement
import Definitions.hex_3c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCutoffFunctionTorusGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.LinDesc

theorem GlobalTheory.JR.LinDesc.exists_cutoff_torus : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (r : ℕ) (τ : A.K) (p : Fin r → F) (hG : A.IsGen τ p) (lam : F), ∀ (μK : Measure A.K), μK.IsAddHaarMeasure → ∀ f' : Gl r F → ℂ, IsTest f' → ∃ α : GL (Fin r) F → ℝ, IsLocallyConstant α ∧ HasCompactSupport α ∧ (∀ g, 0 ≤ α g) ∧ ∀ g : GL (Fin r) F, (∃ v w : Fin r → F, f' ((g : Matrix (Fin r) (Fin r) F) * companion p * ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F), v, w, lam) ≠ 0) → ∀ s₀ : A.Kˣ, ∫ s, α (g * LinDesc.tm A hG s₀ * LinDesc.tm A hG s) ∂(LinDesc.unitsMeas A μK) = 1 := by sorry
