-- Prove2me | Theorems.hex_35.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_wd_memLp_iff
-- name    : ReciprocityTheory.ChartRestriction.DS.wd_memLp_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:40:32.960489+00:00
-- url     : https://prove2.me/theorems/358774fb-5525-57a0-b29e-6100853317a9
-- title:
--   DS: wd mem Lp iff
-- statement:
--   The DS construction uses the wd mem Lp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/WeightedA.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/WeightedA.lean#L80-L95

import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_55.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamMemLpOfNe
import Definitions.hex_a5.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ClassTwoEntries
import Definitions.hex_da.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroDecay
import Definitions.hex_7e.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryB
import Definitions.hex_29.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_WeightedA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.wd_memLp_iff (i : Fin n) {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hc : Continuous (fun g : Formalism.REAL.UJ ε => f (Formalism.MainNotions.S.umat g))) :
    MemLp (wdF ε f) 2 (Formalism.REAL.muG ε) ↔
      Integrable (fun g => Real.exp (2 * (1 / 2 : ℝ) * Formalism.REAL.hh (Formalism.REAL.toM g)) * ‖f (Formalism.REAL.toM g)‖ ^ 2)
        (Formalism.REAL.muG ε) := by sorry
