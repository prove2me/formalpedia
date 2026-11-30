-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.CapPhi.capelliC_phiS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:17:38.071599+00:00
-- url     : https://prove2.me/submissions/772d4928-71cf-4b0e-b7f0-ee4b4a1cd9ce

import Definitions.hex_4b.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiCapelliStatement
import Definitions.hex_40.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiCas
import Definitions.hex_df.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPhiA
import Definitions.hex_d9.hex_2a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_RowCol
import Definitions.hex_a5.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Central
import Definitions.hex_67.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CapPhi
import Theorems.hex_d2.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_capelliC_negT
import Theorems.hex_9b.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_isGlRep_negE
import Theorems.hex_b4.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_phiS_up
import Theorems.hex_f7.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_phiS_diag
import Theorems.hex_9c.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_capelliC_hw
import Theorems.hex_92.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_cminor_eq_rminor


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
theorem _root_.solution (μ : Fin n → ℤ) (u : ℂ) :
    capelliC (negE (n := n)) u (phiS μ) =
      ((-1) ^ n * ∏ a : Fin n, ((n : ℂ) - 1 - u + -(μ a : ℂ) - ((a : ℕ) : ℂ))) • phiS μ := by
  have hw := capelliC_hw (fun a b => -negE (n := n) b a) (fun a => -(μ a : ℂ)) (phiS μ)
    ((n : ℂ) - 1 - u) (phiS_up μ) (phiS_diag μ)
  rw [capelliC_negT, sub_sub_cancel] at hw
  have hR : capelliC (negE (n := n)) u = rminor (negE (n := n)) id id u :=
    cminor_eq_rminor (negE (n := n)) isGlRep_negE id id u
  have hm : ∀ (A : Module.End ℂ (smoothS n)) (v : smoothS n), ((-1) ^ n * A) v = ((-1 : ℂ) ^ n) • A v := by
    intro A v
    rw [show ((-1 : Module.End ℂ (smoothS n))) ^ n = algebraMap ℂ _ ((-1 : ℂ) ^ n) by simp,
      Module.End.mul_apply, Module.algebraMap_end_apply]
  rw [hm] at hw
  rw [hR, mul_smul, ← hw, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
end ReciprocityTheory.ChartRestriction.DS.S7.CapPhi
