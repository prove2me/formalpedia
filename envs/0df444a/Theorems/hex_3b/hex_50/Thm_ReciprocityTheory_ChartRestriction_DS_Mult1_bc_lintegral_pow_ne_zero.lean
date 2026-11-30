-- Prove2me | Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_lintegral_pow_ne_zero
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.bc_lintegral_pow_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:55:18.222527+00:00
-- url     : https://prove2.me/theorems/3b5029fe-5b61-5764-9367-77512b331b90
-- title:
--   Mult1: bc lintegral pow ne zero
-- statement:
--   The Mult1 construction uses the bc lintegral pow ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConvA.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConvA.lean#L101-L110

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.bc_lintegral_pow_ne_zero {α : Type*} [MeasurableSpace α] (hGL : GNLower) {μ : Measure α}
    (hμ : μ ≠ 0) (φ : α → Mt k r) (hφ : Measurable φ) (hmem : ∀ᵐ x ∂μ, (Matrix.of (φ x) : Mat k r) ∈ GV k r)
    (A : ℝ) : (∫⁻ x, bcPow A (φ x) ∂μ) ≠ 0 := by sorry
