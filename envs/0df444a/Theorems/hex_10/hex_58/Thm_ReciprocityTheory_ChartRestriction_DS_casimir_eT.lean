-- Prove2me | Theorems.hex_10.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_eT
-- name    : ReciprocityTheory.ChartRestriction.DS.casimir_eT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:22:13.758601+00:00
-- url     : https://prove2.me/theorems/10581809-02e1-5c02-8455-2db13d459fa7
-- title:
--   DS: casimir e T
-- statement:
--   The DS construction uses the casimir e T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/CFPrime.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/CFPrime.lean#L37-L41

import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_fa.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARKinv
import Definitions.hex_64.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.casimir_eT (E : Fin n → Fin n → Module.End ℂ M) :
    casimir (eT (n := n) E) = TensorProduct.map (casimir E) LinearMap.id := by sorry
