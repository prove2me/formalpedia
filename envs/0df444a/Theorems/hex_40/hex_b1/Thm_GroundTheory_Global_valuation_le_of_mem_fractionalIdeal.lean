-- Prove2me | Theorems.hex_40.hex_b1.Thm_GroundTheory_Global_valuation_le_of_mem_fractionalIdeal
-- name    : GroundTheory.Global.valuation_le_of_mem_fractionalIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:47:46.436873+00:00
-- url     : https://prove2.me/theorems/40b13713-bd36-51ab-b0a3-99914727befc
-- title:
--   Global: valuation le of mem fractional Ideal
-- statement:
--   The Global construction uses the valuation le of mem fractional Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L17-L29

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.valuation_le_of_mem_fractionalIdeal (v : HeightOneSpectrum (𝓞 K))
    {J : FractionalIdeal (𝓞 K)⁰ K} {y : K} (hy : y ∈ J) :
    v.valuation K y ≤ exp (-FractionalIdeal.count K v J) := by sorry
