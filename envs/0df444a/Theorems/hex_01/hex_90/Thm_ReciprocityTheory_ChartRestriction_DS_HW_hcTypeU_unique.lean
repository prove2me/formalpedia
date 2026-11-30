-- Prove2me | Theorems.hex_01.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hcTypeU_unique
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.hcTypeU_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:36.83406+00:00
-- url     : https://prove2.me/theorems/0190c2f4-6d76-560e-b7ed-e40bb837615d
-- title:
--   HW: hc Type U unique
-- statement:
--   The HW construction uses the hc Type U unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/UniqueU.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/UniqueU.lean#L26-L44

import Definitions.hex_7b.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHC
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7

theorem ReciprocityTheory.ChartRestriction.DS.HW.hcTypeU_unique {k : ℕ} {u : Fin k → ℝ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)) (π' : Matrix (Fin k) (Fin k) ℂ → (H' →L[ℂ] H'))
    (hπ : Formalism.MainNotions.S.IsHCTypeU k u π) (hπ' : Formalism.MainNotions.S.IsHCTypeU k u π') :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k), ∀ v : H, π' g (U v) = U (π g v) := by sorry
