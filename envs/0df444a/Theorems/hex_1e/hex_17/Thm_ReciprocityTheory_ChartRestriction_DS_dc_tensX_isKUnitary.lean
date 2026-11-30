-- Prove2me | Theorems.hex_1e.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_dc_tensX_isKUnitary
-- name    : ReciprocityTheory.ChartRestriction.DS.dc_tensX_isKUnitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:29:34.69407+00:00
-- url     : https://prove2.me/theorems/1e17a203-01a8-52bb-9aff-db9260aa11ba
-- title:
--   DS: dc tens X is KUnitary
-- statement:
--   The DS construction uses the dc tens X is KUnitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompB.lean#L279-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompB.lean#L279-L292

import Definitions.hex_75.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Unitarize
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_7c.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompA
import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

theorem ReciprocityTheory.ChartRestriction.DS.dc_tensX_isKUnitary {dual : Bool} {E : Fin n → Fin n → Module.End ℂ D} (hU : IsKUnitary ε E) :
    IsKUnitary ε (dc_tensX dual E) := by sorry
