-- Prove2me | Theorems.hex_09.hex_4b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_exists_bump_406d1c344126
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_exists_bump_406d1c344126
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:57:48.771478+00:00
-- url     : https://prove2.me/theorems/094bbeee-f43a-5d1a-9aad-e65cf1eb4b7a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Sd Exist exists bump 406d1c344126: P2 M Global Theory Companion Theory Hypotheses  Sd Exist exists bump 406d1c344126
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Sd Exist exists bump 406d1c344126 construction uses the P2 M Global Theory Companion Theory Hypotheses  Sd Exist exists bump 406d1c344126 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L155-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L155-L224

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_54.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualAdelicMeasures
import Definitions.hex_91.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTwistBySymmetricAuto
import Definitions.hex_d8.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquiv
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_58.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeight
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
import Theorems.hex_1c.hex_72.Thm_GlobalTheory_LowTypeRestriction_exists_bump
import Theorems.hex_07.hex_f0.Thm_GlobalTheory_Orb_exists_bump

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SdExist
open MeasureTheory Topology
open GroundTheory.Automorphic.GJMatrix GroundTheory.Global NumberField NumberField.mixedEmbedding
  IsDedekindDomain
open scoped SchwartzMap
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_exists_bump_406d1c344126 (z : ι → AdeleRing (𝓞 K) K) (U : Set (ι → AdeleRing (𝓞 K) K)) (hU : U ∈ 𝓝 z) :
    ∃ r : (ι → AdeleRing (𝓞 K) K) → ℝ, Continuous r ∧ (∀ x, 0 ≤ r x) ∧ 0 < r z ∧
      (∀ x, r x ≠ 0 → x ∈ U) ∧ (fun x => (r x : ℂ)) ∈ schwartzBruhatPi K ι := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«SdExist».«exists_bump» := P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_exists_bump_406d1c344126
