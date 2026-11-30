-- Prove2me | Theorems.hex_28.hex_1b.Thm_GroundTheory_Automorphic_Adele2_schwartzBruhatTensor2_add
-- name    : GroundTheory.Automorphic.Adele2.schwartzBruhatTensor2_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:13.567859+00:00
-- url     : https://prove2.me/theorems/281b597c-2fe0-59c3-8d41-bbf2d0a1d657
-- title:
--   Adele2: schwartz Bruhat Tensor2 add
-- statement:
--   The Adele2 construction uses the schwartz Bruhat Tensor2 add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L274-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L274-L277

import Mathlib
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
  Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.Adele2.schwartzBruhatTensor2_add (φ : 𝓢(Fin 2 → mixedSpace K, ℂ)) (g h : (Fin 2 → 𝔸ᶠ[K]) → ℂ) :
    schwartzBruhatTensor2 φ (g + h) = schwartzBruhatTensor2 φ g + schwartzBruhatTensor2 φ h := by sorry
