-- Prove2me | Theorems.hex_0d.hex_bd.Thm_UpperTheory_HilbertEisensteinWeightOne_PoissonSummationAdelic_isEmpty_complexPlaces
-- name    : UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.isEmpty_complexPlaces
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:54:01.26935+00:00
-- url     : https://prove2.me/theorems/0dbd42f6-fc25-5a27-81c8-3bae25bfcf1a
-- title:
--   Poisson Summation Adelic: is Empty complex Places
-- statement:
--   The Poisson Summation Adelic construction uses the is Empty complex Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/IsProbabilityMeasureComplexPart.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/IsProbabilityMeasureComplexPart.lean#L77-L78

import Definitions.hex_56.hex_5e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_Imports
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_13.hex_39.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IsProbabilityMeasureComplexPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory GroundTheory.Global Complex
open scoped Classical FourierTransform
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic
variable (F : Type) [Field F] [NumberField F]

theorem UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.isEmpty_complexPlaces [IsTotallyReal F] : IsEmpty {w : InfinitePlace F // IsComplex w} := by sorry
