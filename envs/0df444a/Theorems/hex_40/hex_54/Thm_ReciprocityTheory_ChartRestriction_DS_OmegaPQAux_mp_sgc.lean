-- Prove2me | Theorems.hex_40.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_mp_sgc
-- name    : ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.mp_sgc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:56:00.342948+00:00
-- url     : https://prove2.me/theorems/4054c9b3-c97c-567b-8d69-519694f4806b
-- title:
--   Omega PQAux: mp sgc
-- statement:
--   The Omega PQAux construction uses the mp sgc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L185-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L185-L188

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.mp_sgc {ε : Fin n → Bool} (q : Qp ε) : MeasurePreserving (sgc q) volume volume := by sorry
