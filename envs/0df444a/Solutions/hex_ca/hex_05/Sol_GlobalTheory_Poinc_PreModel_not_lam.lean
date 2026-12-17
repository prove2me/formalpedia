-- Prove2me | solution 1 for GlobalTheory.Poinc.PreModel.not_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:01.737484+00:00
-- url     : https://prove2.me/submissions/93cc9ea7-abda-4c79-940f-0b7a01e4ad57

import Mathlib
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateNontrivial
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsUnitTermZero
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing GlobalTheory.PolFan GlobalTheory.LocM
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.PreModel
open TateSys
namespace GlobalTheory.Poinc.PreModel
theorem _root_.solution : ¬ const.abelian₂ := by
  rintro ⟨C, hC⟩
  obtain ⟨h, hh, hd⟩ := hC cpt rfl (0 : Fin 1) (show const.X cpt from (1 : ℤ)) (one_ne_zero : (1 : ℤ) ≠ 0)
  have h0 : h = 0 := by rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hh
  subst h0
  rw [map_zero, zero_dvd_iff] at hd
  exact pow_ne_zero _ (PowerSeries.X_ne_zero (R := ℚ)) hd
end GlobalTheory.Poinc.PreModel
