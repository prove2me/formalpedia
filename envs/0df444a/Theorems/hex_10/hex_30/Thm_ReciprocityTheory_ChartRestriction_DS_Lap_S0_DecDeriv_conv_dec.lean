-- Prove2me | Theorems.hex_10.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDeriv_conv_dec
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv.conv_dec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:18:20.570746+00:00
-- url     : https://prove2.me/theorems/1030cf17-3b14-5315-b473-432b28a39646
-- title:
--   Dec Deriv: conv dec
-- statement:
--   The Dec Deriv construction uses the conv dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecDeriv.lean#L127-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecDeriv.lean#L127-L198

import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_33.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDerivA
import Definitions.hex_8a.hex_7d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecRepro
import Definitions.hex_df.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PsiFunct
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv.conv_dec {n : ℕ} (hn : 0 < n) (ε : Fin n → Bool) (ν : Measure (S7.UJ ε)) [ν.IsHaarMeasure]
    (β : Matrix (Fin n) (Fin n) ℂ → ℂ) (hβ : Continuous β) (hβc : HasCompactSupport β)
    (φ : Matrix (Fin n) (Fin n) ℂ → ℂ) {C0 a : ℝ} (ha : 0 ≤ a)
    (hφ : ∀ g ∈ UJset ε, ‖φ g‖ ≤ C0 * frob g ^ (-a)) :
    ∃ C : ℝ, ∀ g ∈ UJset ε, ‖∫ y, β (S7.toM y) * φ (g * S7.toM y) ∂ν‖ ≤ C * frob g ^ (-a) := by sorry
