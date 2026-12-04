-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.alpBound_body
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:55.986211+00:00
-- url     : https://prove2.me/submissions/0934ef28-8434-46fd-b231-2668304f2919

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_52.hex_14.Thm_Formalism_L2_SG_Pf_LocModel_two_le_qPl
import Theorems.hex_98.hex_65.Thm_Formalism_L2_SG_Pf_LocModel_aPD_bounds
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Classical
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocModel
theorem _root_.solution (D : Formalism.BasicNotions.D7) : AlpBoundBody D := by
  intro hk u u' p
  have hk1 : 1 ≤ D.R.k := by omega
  have hq := two_le_qPl p
  have hx0 : 0 ≤ (qPl p)⁻¹ := inv_nonneg.2 (by linarith)
  have hx1 : (qPl p)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    first
    | exact inv_anti₀ (by norm_num) hq
    | exact inv_le_inv_of_le (by norm_num) hq
  obtain ⟨a1, a2⟩ := aPD_bounds hk1 p (D.mem u).A.T
  obtain ⟨b1, b2⟩ := aPD_bounds hk1 p (D.mem u').A.T
  rw [← inv_pow]
  set m := D.R.k - 2 * D.R.rS - 2 with hm
  set x := (qPl p)⁻¹ with hx
  have hxm := pow_nonneg hx0 m
  have hxk : x ^ D.R.k ≤ x ^ m / 4 := by
    have h2 : x ^ D.R.k ≤ x ^ (m + 2) := pow_le_pow_of_le_one hx0 (by linarith) (by omega)
    have h3 : x ^ (m + 2) = x ^ m * x * x := by ring
    have h4 : x ^ m * x ≤ x ^ m * (1 / 2) := mul_le_mul_of_nonneg_left hx1 hxm
    have h5 : x ^ m * x * x ≤ x ^ m * x * (1 / 2) := mul_le_mul_of_nonneg_left hx1 (mul_nonneg hxm hx0)
    rw [h3] at h2
    linarith
  unfold Formalism.L2.SG.DataInst.alpD
  split_ifs
  · constructor
    · exact le_trans (Real.exp_le_exp.2 (by linarith)) a1
    · exact le_trans a2 (Real.exp_le_exp.2 (by linarith))
  · constructor
    · calc Real.exp (-(2 * x ^ m)) ≤ Real.exp (-(4 * x ^ D.R.k)) * Real.exp (-(4 * x ^ D.R.k)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        _ ≤ _ := mul_le_mul a1 b1 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le a1)
    · calc _ ≤ Real.exp (2 * x ^ D.R.k) * Real.exp (2 * x ^ D.R.k) :=
            mul_le_mul a2 b2 (le_trans (Real.exp_pos _).le b1) (Real.exp_pos _).le
        _ ≤ Real.exp (2 * x ^ m) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
end Formalism.L2.SG.Pf.LocModel
