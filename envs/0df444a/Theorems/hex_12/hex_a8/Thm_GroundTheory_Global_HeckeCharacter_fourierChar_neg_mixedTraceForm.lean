-- Prove2me | Theorems.hex_12.hex_a8.Thm_GroundTheory_Global_HeckeCharacter_fourierChar_neg_mixedTraceForm
-- name    : GroundTheory.Global.HeckeCharacter.fourierChar_neg_mixedTraceForm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:40.579249+00:00
-- url     : https://prove2.me/theorems/12a8d95c-277c-549e-9dcf-fd6405aba7be
-- title:
--   Hecke Character: fourier Char neg mixed Trace Form
-- statement:
--   The Hecke Character construction uses the fourier Char neg mixed Trace Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierInfinite.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierInfinite.lean#L60-L66

import Mathlib
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_21.hex_25.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace MeasureTheory Complex ComplexConjugate NumberField.mixedEmbedding
open scoped Real FourierTransform Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.fourierChar_neg_mixedTraceForm (x y : mixedSpace K) :
    ((𝐞 (-mixedTraceForm K x y) : Circle) : ℂ) =
      (∏ w : {w // IsReal w}, ((𝐞 (-(x.1 w * y.1 w)) : Circle) : ℂ)) *
        ∏ w : {w // IsComplex w}, ((𝐞 (-(2 * (x.2 w * y.2 w).re)) : Circle) : ℂ) := by sorry
