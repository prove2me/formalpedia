-- Prove2me | Theorems.hex_43.hex_e8.Thm_GroundTheory_Global_lintegral_unitsMeasure_le
-- name    : GroundTheory.Global.lintegral_unitsMeasure_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:44:54.162905+00:00
-- url     : https://prove2.me/theorems/43e8e528-4861-5641-b9f3-f46ce2ab6130
-- title:
--   Global: lintegral units Measure le
-- statement:
--   The Global construction uses the lintegral units Measure le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L57-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L57-L71

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
open GroundTheory GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
variable {K : Type*} [Field K]

theorem GroundTheory.Global.lintegral_unitsMeasure_le {F : Type*} [NormedField F] [LocallyCompactSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F) (m : ℕ)
    {g : F → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂unitsMeasure μ m ≤ ∫⁻ z, ENNReal.ofReal (‖z‖ ^ m)⁻¹ * g z ∂μ := by sorry
