-- Prove2me | Theorems.hex_35.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_ofFn_prod_intertwine
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.ofFn_prod_intertwine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:31:55.635639+00:00
-- url     : https://prove2.me/theorems/356e3a70-9717-59cb-8cac-cc486dbec193
-- title:
--   Capelli Minor Restriction: of Fn prod intertwine
-- statement:
--   The Capelli Minor Restriction construction uses the of Fn prod intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalPA.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalPA.lean#L33-L42

import Definitions.hex_4b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HaarRightStatement
import Definitions.hex_be.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HasDerivAtExp
import Definitions.hex_31.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TMapSpec
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Definitions.hex_33.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPA
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.ofFn_prod_intertwine (S : Submodule ℂ M) :
    ∀ (p : ℕ) (f : Fin p → Module.End ℂ S) (g : Fin p → Module.End ℂ M),
      (∀ j, S.subtype ∘ₗ f j = g j ∘ₗ S.subtype) →
      S.subtype ∘ₗ (List.ofFn f).prod = (List.ofFn g).prod ∘ₗ S.subtype
  := by sorry
