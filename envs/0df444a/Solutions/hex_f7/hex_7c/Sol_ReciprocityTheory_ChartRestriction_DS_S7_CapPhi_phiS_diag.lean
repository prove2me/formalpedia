-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.CapPhi.phiS_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:09:44.970088+00:00
-- url     : https://prove2.me/submissions/c79a036c-060f-488c-9573-a21194740dea

import Definitions.hex_4b.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiCapelliStatement
import Definitions.hex_40.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiCas
import Definitions.hex_df.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPhiA
import Definitions.hex_d9.hex_2a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_RowCol
import Definitions.hex_a5.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Central
import Definitions.hex_67.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CapPhi
import Theorems.hex_4e.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_negE_apply
import Theorems.hex_93.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_negE_apply_out
import Theorems.hex_10.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_phiS_eqOn
import Theorems.hex_cf.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_lhol_congr
import Theorems.hex_6e.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_S7_lhol_phiM_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.S7.CapPhi
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
namespace ReciprocityTheory.ChartRestriction.DS.S7.CapPhi
theorem _root_.solution (μ : Fin n → ℤ) (a : Fin n) : (-negE a a) (phiS μ) = (-(μ a : ℂ)) • phiS μ := by
  apply Subtype.ext
  funext z
  show -((negE a a (phiS μ) : smoothS n) : Matrix (Fin n) (Fin n) ℂ → ℂ) z =
    (-(μ a : ℂ)) • ((phiS μ : smoothS n) : Matrix (Fin n) (Fin n) ℂ → ℂ) z
  by_cases hz : z ∈ OmegaSet n
  · rw [negE_apply _ _ _ hz, ← lhol_congr (phiS_eqOn μ) hz, lhol_phiM_diag μ a hz, ← phiS_eqOn μ hz,
      smul_eq_mul]
    ring
  · rw [negE_apply_out _ _ _ hz]
    show -(0 : ℂ) = (-(μ a : ℂ)) • (OmegaSet n).indicator (PhiM μ) z
    rw [Set.indicator_of_notMem hz, smul_zero, neg_zero]
end ReciprocityTheory.ChartRestriction.DS.S7.CapPhi
