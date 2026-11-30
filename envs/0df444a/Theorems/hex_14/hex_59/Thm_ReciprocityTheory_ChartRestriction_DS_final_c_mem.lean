-- Prove2me | Theorems.hex_14.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_final_c_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.final_c_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:46:53.658529+00:00
-- url     : https://prove2.me/theorems/1459eb46-0a23-5a1e-bbc9-d047ef1f0a13
-- title:
--   DS: final c mem
-- statement:
--   The DS construction uses the final c mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/DiscreteSeriesUniqueLargeGap.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/DiscreteSeriesUniqueLargeGap.lean#L66-L75

import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_4b.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AllSmoothOfKType
import Definitions.hex_2e.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalA
import Definitions.hex_ed.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalExists
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.final_c_mem {P P' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hP : Formalism.MainNotions.S.IsCayleyU k r ε P) (hP' : Formalism.MainNotions.S.IsCayleyU k r ε P') :
    P' * Pᴴ ∈ Formalism.MainNotions.S.UJset ε := by sorry
