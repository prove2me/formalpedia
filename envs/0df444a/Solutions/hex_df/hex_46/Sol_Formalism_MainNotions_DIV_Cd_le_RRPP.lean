-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Cd_le_RRPP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:51:55.095921+00:00
-- url     : https://prove2.me/submissions/4491b482-10bd-4ce9-93f8-3c0db12fee54

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_62.hex_92.Thm_Formalism_MainNotions_DIV_one_le_rdE
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (CP AP Crr : ℝ) (hR : 2 ≤ Crr) (hC : 16 ≤ CP) (hA : 7 ≤ AP)
    (d : ℕ) (hd : d ≤ 2 * D.R.f * D.R.r) :
    (d : ℝ) ^ 5 * (D.R.f : ℝ) ^ 2 * D.host.rdE ^ 2 / 2 ≤ sizeConstantAtParamsWeight.RR D Crr * sizeConstantAtParamsWeight.PP D L CP AP := by
  have hf : (1 : ℝ) ≤ D.R.f := by
    have : 1 ≤ D.R.f := by unfold Ranks.f Ranks.n; have := D.R.ord_pos; omega
    exact_mod_cast this
  have hr : (1 : ℝ) ≤ D.R.r := by
    have : 1 ≤ D.R.r := by unfold Ranks.r; have := D.R.two_le_m; omega
    exact_mod_cast this
  have hrd := one_le_rdE D
  have hd' : (d : ℝ) ≤ 2 * D.R.f * D.R.r := by exact_mod_cast hd
  have hfr : (1 : ℝ) ≤ (D.R.f : ℝ) * D.R.r := by nlinarith
  have hL : 0 ≤ L.sc.L := by unfold Scale.L; exact (Real.rpow_pos_of_pos (by linarith [L.sc.one_lt_alt]) _).le
  have hL1 : 1 ≤ L.sc.L := by unfold Scale.L; exact Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  set B : ℝ := (D.R.f : ℝ) * (D.R.r : ℝ) * L.sc.L with hB
  have hB1 : (D.R.f : ℝ) * D.R.r ≤ B := by rw [hB]; exact le_mul_of_one_le_right (by linarith) hL1
  have hB3 : ((D.R.f : ℝ) * D.R.r) ^ 7 ≤ B ^ AP := by
    calc ((D.R.f : ℝ) * D.R.r) ^ 7 ≤ B ^ 7 := pow_le_pow_left₀ (by linarith) hB1 7
      _ = B ^ (7 : ℝ) := by norm_cast
      _ ≤ B ^ AP := Real.rpow_le_rpow_of_exponent_le (by linarith) hA
  have hRR : D.host.rdE ^ 2 ≤ sizeConstantAtParamsWeight.RR D Crr := by
    unfold sizeConstantAtParamsWeight.RR WeightFamilies.RRv
    calc D.host.rdE ^ 2 = D.host.rdE ^ (2 : ℝ) := by norm_cast
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hrd hR
  have hPP : 16 * ((D.R.f : ℝ) * D.R.r) ^ 7 ≤ sizeConstantAtParamsWeight.PP D L CP AP := by
    unfold sizeConstantAtParamsWeight.PP placeRankTwoOne.PP
    rw [← hB]
    have h0 : 0 ≤ ((D.R.f : ℝ) * D.R.r) ^ 7 := by positivity
    nlinarith
  have h1 : (d : ℝ) ^ 5 * (D.R.f : ℝ) ^ 2 / 2 ≤ 16 * ((D.R.f : ℝ) * D.R.r) ^ 7 := by
    have hd2 : (d : ℝ) ^ 5 ≤ (2 * D.R.f * D.R.r) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 5
    have h2 : (d : ℝ) ^ 5 * (D.R.f : ℝ) ^ 2 ≤ (2 * D.R.f * D.R.r) ^ 5 * (D.R.f : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hd2 (by positivity)
    have h3 : (2 * (D.R.f : ℝ) * D.R.r) ^ 5 * (D.R.f : ℝ) ^ 2 ≤ 32 * ((D.R.f : ℝ) * D.R.r) ^ 7 := by
      have e : (2 * (D.R.f : ℝ) * D.R.r) ^ 5 * (D.R.f : ℝ) ^ 2 * (D.R.r : ℝ) ^ 2 = 32 * ((D.R.f : ℝ) * D.R.r) ^ 7 := by ring
      have h4 : 0 ≤ (2 * (D.R.f : ℝ) * D.R.r) ^ 5 * (D.R.f : ℝ) ^ 2 := by positivity
      have hr2 : (1 : ℝ) ≤ (D.R.r : ℝ) ^ 2 := one_le_pow₀ hr
      rw [← e]
      exact le_mul_of_one_le_right h4 hr2
    linarith
  have h5 : 0 ≤ (d : ℝ) ^ 5 * (D.R.f : ℝ) ^ 2 / 2 := by positivity
  calc (d : ℝ) ^ 5 * (D.R.f : ℝ) ^ 2 * D.host.rdE ^ 2 / 2
      = D.host.rdE ^ 2 * ((d : ℝ) ^ 5 * (D.R.f : ℝ) ^ 2 / 2) := by ring
    _ ≤ sizeConstantAtParamsWeight.RR D Crr * sizeConstantAtParamsWeight.PP D L CP AP :=
      mul_le_mul hRR (h1.trans hPP) h5 (le_trans (by positivity) hRR)
end Formalism.MainNotions.DIV
