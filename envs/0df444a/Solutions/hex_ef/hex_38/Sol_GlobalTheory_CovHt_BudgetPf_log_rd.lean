-- Prove2me | solution 1 for GlobalTheory.CovHt.BudgetPf.log_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:58:32.185484+00:00
-- url     : https://prove2.me/submissions/f2e591d2-819e-4f1f-9e65-68ef608d25db

import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivPredLeReal
import Definitions.hex_4a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1Bound
import Definitions.hex_1d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDividedSlopeWeightsBaseHeight
import Definitions.hex_66.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadLeAt
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatMulLogLeLog
import Definitions.hex_98.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDivPredMemOfPrime
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BudgetOfSizeAndWeight
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_be.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_disc
import Theorems.hex_5b.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_disc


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
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.BudgetPf
namespace GlobalTheory.CovHt.BudgetPf
theorem _root_.solution {D : D7} {L : SizeData₂ D} {PP A M : ℝ} (h : HostNum D L PP A M) :
    0 ≤ Real.log D.host.rdE ∧ Real.log D.host.rdE ≤ 2 * L.sc.L := by
  have hd : (0 : ℝ) < |(discr D.host.E : ℝ)| := by
    rw [abs_pos]; exact_mod_cast discr_ne_zero D.host.E
  have h0 : 0 ≤ Real.log |(discr D.host.E : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hf : (8 : ℝ) ≤ D.R.f := by exact_mod_cast h.f8
  have := h.disc
  unfold Formalism.BasicNotions.Host.rdE
  rw [Real.log_rpow hd, h.deg]
  push_cast
  refine ⟨by positivity, ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith
end GlobalTheory.CovHt.BudgetPf
