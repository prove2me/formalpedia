-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.slm_exists_ret
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:53:47.268036+00:00
-- url     : https://prove2.me/submissions/3ead8bd2-90db-4646-a67f-c21b222ae5e5

import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_e8.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CayleyChartDomainIsOpen
import Theorems.hex_9b.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_slm_V_open
import Theorems.hex_df.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_slm_ret_cd
import Theorems.hex_46.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_slm_ret_inUJ
import Theorems.hex_bd.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_slm_ret_self
import Theorems.hex_e7.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_slm_mem_V

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
local notation "JJ" => Formalism.REAL.Jm
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) {g0 : Matrix (Fin n) (Fin n) ℂ} (hg0 : Formalism.REAL.inUJ ε g0) :
    ∃ (V : Set (Matrix (Fin n) (Fin n) ℂ)) (γ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ),
      IsOpen V ∧ g0 ∈ V ∧ ContDiffOn ℝ ∞ γ V ∧ (∀ g ∈ V, Formalism.REAL.inUJ ε (γ g)) ∧
        ∀ g ∈ V, Formalism.REAL.inUJ ε g → γ g = g :=
  ⟨slmV ε g0, slmRet ε g0, slm_V_open ε g0, slm_mem_V hg0, slm_ret_cd ε g0, slm_ret_inUJ hg0, slm_ret_self hg0⟩
end ReciprocityTheory.ChartRestriction.DS
