-- Prove2me | solution 1 for PositivityTheory.RgFd.phiCont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:04:41.819368+00:00
-- url     : https://prove2.me/submissions/6513c49d-18c4-4a39-adb3-e92e036a60c1

import Definitions.hex_8c.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_PositiveDefiniteConjugates_PhiMul
import Definitions.hex_39.hex_56.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LocalA
import Definitions.hex_7c.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ContinuousOnFderivPhiP
import Definitions.hex_a9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_PositiveDefiniteConjugates_PhiCont
import Theorems.hex_b3.hex_e5.Thm_PositivityTheory_RgFd_continuous_pP
import Theorems.hex_87.hex_0c.Thm_PositivityTheory_RgFd_pP_posDef
import Theorems.hex_33.hex_67.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_continuous_toMK__f840e4671769
import Theorems.hex_dc.hex_a9.Thm_PositivityTheory_RgFd_posDef_conj_toMK
import Theorems.hex_79.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_continuous_toMK_inv
import Theorems.hex_9c.hex_22.Thm_ReciprocityTheory_ChartRestriction_DS_S7_isOpen_omega
import Theorems.hex_2e.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_S7_phiM_differentiableOn
import Theorems.hex_5c.hex_91.Thm_ReciprocityTheory_ChartRestriction_DS_S7_posSet_subset_omega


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
open scoped ComplexOrder
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace PositivityTheory.RgFd
theorem _root_.solution : PhiCont := by
  intro n ε μ
  have hY : Continuous fun z : UJ ε × KG ε => toMK z.2⁻¹ * pP (toM z.1) * toMK z.2 :=
    ((Ps1.continuous_toMK_inv.comp continuous_snd).matrix_mul ((continuous_pP ε).comp continuous_fst)).matrix_mul
      (Ps1.continuous_toMK'.comp continuous_snd)
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hpd := posDef_conj_toMK z.2 (pP_posDef z.1)
  have hΩ : toMK z.2⁻¹ * pP (toM z.1) * toMK z.2 ∈ OmegaSet n := posSet_subset_omega hpd
  have hc : ContinuousAt (PhiM μ) (toMK z.2⁻¹ * pP (toM z.1) * toMK z.2) :=
    ((phiM_differentiableOn μ).continuousOn).continuousAt (isOpen_omega.mem_nhds hΩ)
  show ContinuousAt (fun z : UJ ε × KG ε => (PhiM μ (toMK z.2⁻¹ * pP (toM z.1) * toMK z.2)).re) z
  exact Complex.continuous_re.continuousAt.comp
    (hc.comp (f := fun z : UJ ε × KG ε => toMK z.2⁻¹ * pP (toM z.1) * toMK z.2) hY.continuousAt)
end PositivityTheory.RgFd
