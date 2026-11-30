-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.gradDensNonneg_thm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T13:14:50.841551+00:00
-- url     : https://prove2.me/submissions/157821a5-fd47-4713-a274-891505c1c498

import Definitions.hex_81.hex_07.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsSt
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_ba.hex_f9.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_MaDensCompEqZeroOfRankLt
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Theorems.hex_7d.hex_2c.Thm_ReciprocityTheory_AnForm_A_gradMat_eq_vecMulVec
import Theorems.hex_a0.hex_2b.Thm_ReciprocityTheory_AnForm_A_hessC_posSemidef_of_levi
import Theorems.hex_af.hex_e8.Thm_ReciprocityTheory_AnForm_A_re_mdisc_cons_vecMulVec_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
variable {n : ℕ}
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution : GradDensNonnegStatement := by
  intro n φ v U hU hφ hl z hz
  have hB : ∀ i, (hessC (φ i) z).PosSemidef := fun i =>
    hessC_posSemidef_of_levi _ _ ((hφ i).contDiffAt (hU.mem_nhds hz)) (hl i z hz)
  unfold gradDens
  rw [gradMat_eq_vecMulVec]
  exact mul_nonneg (by positivity) (re_mdisc_cons_vecMulVec_nonneg _ _ hB)
end ReciprocityTheory.AnForm.A
