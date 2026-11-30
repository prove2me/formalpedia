-- Prove2me | Theorems.hex_27.hex_64.Thm_GroundTheory_Global_lintegral_eq_tsum_of_forall_mul_eq
-- name    : GroundTheory.Global.lintegral_eq_tsum_of_forall_mul_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:48.985401+00:00
-- url     : https://prove2.me/theorems/27645881-79df-49a2-bbc5-660b465e0107
-- title:
--   Global: lintegral eq tsum of forall mul eq
-- statement:
--   The Global construction uses the lintegral eq tsum of forall mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L32-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L32-L61

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem GroundTheory.Global.lintegral_eq_tsum_of_forall_mul_eq (μ : Measure G) [μ.IsMulLeftInvariant]
    {W : Subgroup G} (hW : IsOpen (W : Set G)) {F : G → ℝ≥0∞}
    (hF : ∀ x, ∀ w ∈ W, F (x * w) = F x) :
    ∫⁻ x, F x ∂μ = ∑' c : G ⧸ W, F c.out * μ W := by sorry
