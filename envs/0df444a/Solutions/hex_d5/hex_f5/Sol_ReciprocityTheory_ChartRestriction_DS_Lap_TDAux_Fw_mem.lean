-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.Fw_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:23:48.096986+00:00
-- url     : https://prove2.me/submissions/7198b4c6-c85c-40fd-9150-66c8097fce5f

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Theorems.hex_c7.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_genSub_stable
import Theorems.hex_6c.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_tensVd_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module ℂ M]
    (E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ M) (V : Submodule ℂ M)
    {f : Fin (2 * r + k + 1) → M} (hf : ∀ c, f c ∈ genSub E V) :
    ∀ (wd : List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) c, Fw E wd f c ∈ genSub E V
  | [], c => hf c
  | p :: wd, c => by
      show LemK.tensVd E p.1 p.2 (Fw E wd f) c ∈ genSub E V
      rw [tensVd_apply]
      refine Submodule.sub_mem _ (genSub_stable E V _ _ (solution E V hf wd c)) ?_
      split_ifs
      · exact solution E V hf wd p.1
      · exact Submodule.zero_mem _
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
