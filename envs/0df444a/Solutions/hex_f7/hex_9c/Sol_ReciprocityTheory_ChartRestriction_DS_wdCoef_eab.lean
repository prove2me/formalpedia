-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.wdCoef_eab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:44:33.286264+00:00
-- url     : https://prove2.me/submissions/26aecd95-db0c-46b8-81d6-d19948d3c3c0

import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_55.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamMemLpOfNe
import Definitions.hex_a5.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ClassTwoEntries
import Definitions.hex_da.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroDecay
import Definitions.hex_7e.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryB
import Definitions.hex_29.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_WeightedA
import Theorems.hex_1b.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_wdCoef_apply
import Theorems.hex_0e.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eabV_clm
import Theorems.hex_b8.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eab_eq
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff
import Theorems.hex_ca.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_orbit_ecV
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
import Theorems.hex_b7.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_smE_apply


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
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (w : L2 ε) (x : smD ε (rreg ε)) (a b : Fin n) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : inUJ ε g) : Formalism.REAL.Eab ε a b (wdCoef ε w x) g = wdCoef ε w (smE ε (rreg ε) a b x) g := by
  have hv : IsSmoothVecU ε (rreg ε) (x : L2 ε) := (mem_smD_iff ε (rreg ε) _).1 x.2
  rw [icx_eab_eq, wdCoef_apply, smE_apply (rreg_isURepOn ε), orbit_ecV (rreg_isURepOn ε) _ hv hg]
  exact icx_eabV_clm (innerSL ℂ w) hv a b hg
end ReciprocityTheory.ChartRestriction.DS
