-- Prove2me | solution 1 for GlobalTheory.CovHt.ShortPf.log_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:10:48.316406+00:00
-- url     : https://prove2.me/submissions/1ff7045e-5b83-4e5d-a492-9d036c6a4850

import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_06.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatConstantAbsLeNineExplicitStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeLogFormAbsLe
import Definitions.hex_9d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeBoundStatement
import Definitions.hex_4a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1Bound
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortOfInputs
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_9f.hex_b9.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_pos
import Theorems.hex_cf.hex_51.Thm_GlobalTheory_FlatRow_IsSqNorm_pos
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_23.hex_f5.Thm_GlobalTheory_MemLoc_TPhi_log_pow
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.ShortPf
namespace GlobalTheory.CovHt.ShortPf
theorem _root_.solution {D : D7} {L : SizeData₂ D} {PP A M : ℝ} (h : HostNum D L PP A M) :
    Real.log ((D.host.g 0 * D.host.g 1 * 15 ^ expL L.sc.L : ℕ) : ℝ) ≤ 30 * L.sc.L := by
  have hL := h.big.2.1
  have g0 : (0 : ℝ) < D.host.g 0 := by exact_mod_cast (D.host.g_prime 0).pos
  have g1 : (0 : ℝ) < D.host.g 1 := by exact_mod_cast (D.host.g_prime 1).pos
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have a1 : (expL L.sc.L : ℝ) * Real.log 3 ≤ 3 * L.sc.L :=
    (le_div_iff₀ l3).1 (Nat.floor_le (div_nonneg (by linarith) l3.le))
  have a2 : Real.log 15 ≤ 3 * Real.log 3 := by
    have : Real.log ((3 : ℝ) ^ 3) = 3 * Real.log 3 := by rw [Real.log_pow]; norm_num
    rw [← this]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg (α := ℝ) (expL L.sc.L))
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul g0.ne' g1.ne', Real.log_pow]
  linarith [h.logg 0, h.logg 1]
end GlobalTheory.CovHt.ShortPf
