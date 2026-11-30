-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.prime_sum_step_of_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:55.131265+00:00
-- url     : https://prove2.me/submissions/bb959940-4672-42da-8e60-08c37535bfa3

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_40.hex_e6.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_card_resid
import Theorems.hex_00.hex_49.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_primeSum_summable
import Theorems.hex_e6.hex_54.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_two_le_absNorm
import Theorems.hex_59.hex_38.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_num_pow
import Theorems.hex_1a.hex_21.Thm_Formalism_MainNotions_BridgeLemma_finrank_base_field_eq_degree
import Theorems.hex_b2.hex_49.Thm_Formalism_MainNotions_BridgeLemma_prime_ideal_norm_rpow_sum_le
import Theorems.hex_72.hex_36.Thm_Formalism_MainNotions_BridgeLemma_std_two_rS
import Theorems.hex_7b.hex_3a.Thm_Formalism_MainNotions_two_le_absNorm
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.BridgeLemma ValuativeRel IsDedekindDomain NumberField Ideal
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution (D : D7) (Ce : ℝ) (hCe : 4 ≤ Ce) (h1 : D.R.m ^ 4 ≤ D.R.f) (h2 : D.R.f ≤ D.R.k) :
    PrimeSumStep D Ce := by
  have hm := D.R.two_le_m
  have hmr : 2 * D.R.rS + 2 = D.R.m := std_two_rS D
  have hnum := num_pow D.R.k D.R.m D.R.f hm h1 h2
  have h16 : 16 ≤ D.R.m ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ D.R.m ^ 4 := Nat.pow_le_pow_left hm 4
  have h8 : 8 * D.R.m ≤ D.R.m ^ 4 := by
    have : 8 ≤ D.R.m ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ D.R.m ^ 3 := Nat.pow_le_pow_left hm 3
    calc 8 * D.R.m ≤ D.R.m ^ 3 * D.R.m := Nat.mul_le_mul_right _ this
      _ = D.R.m ^ 4 := by ring
  set s : ℕ := D.R.k - D.R.m with hs
  have hs3 : 3 ≤ s := by omega
  have hsZ : (D.R.k : ℤ) - 2 * D.R.rS - 2 = (s : ℤ) := by omega
  have hsR : (D.R.k : ℝ) - 2 * D.R.rS - 3 = (s : ℝ) - 1 := by
    have : (D.R.k : ℝ) = (s : ℝ) + (2 * D.R.rS + 2 : ℕ) := by
      rw [hmr, hs, Nat.cast_sub (by omega)]; ring
    rw [this]; push_cast; ring

  have hterm : ∀ p : PlF D, (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-((D.R.k : ℤ) - 2 * D.R.rS - 2)) =
      ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-(s : ℝ)) := by
    intro p
    rw [card_resid, hsZ, zpow_neg, zpow_natCast, Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp_rw [PrimeSumStep, hterm]
  have hsum := primeSum_summable D.host.F (s : ℝ) (by exact_mod_cast (by omega : 2 ≤ s))
  have hsum' := primeSum_summable D.host.F ((s : ℝ) - 1) (by
    have : (3 : ℝ) ≤ s := by exact_mod_cast hs3
    linarith)
  set SS : ℝ := ∑' p : PlF D, ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-(s : ℝ)) with hSdef
  have hS0 : 0 ≤ SS := tsum_nonneg fun p => by positivity
  have hSle : SS ≤ (D.R.f : ℝ) * 2 ^ (2 - (s : ℝ)) := by
    have := prime_ideal_norm_rpow_sum_le D.host.F (s : ℝ) (by exact_mod_cast (by omega : 2 ≤ s))
    rwa [finrank_base_field_eq_degree D] at this
  have hx : 4 * SS ≤ 1 / 2 := by
    have e : (2 : ℝ) ^ (2 - (s : ℝ)) = 4 / 2 ^ s := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]; norm_num
    have hn : (32 : ℝ) * D.R.f ≤ 2 ^ s := by exact_mod_cast hnum
    have hp : (0 : ℝ) < 2 ^ s := by positivity
    have : (D.R.f : ℝ) * (4 / 2 ^ s) ≤ 1 / 8 := by
      rw [mul_div_assoc', div_le_iff₀ hp]; linarith
    rw [e] at hSle
    linarith
  have hexp : Real.exp (4 * SS) ≤ 1 + 8 * SS := by
    have h0 : 0 ≤ 4 * SS := by positivity
    have hb := Real.exp_bound_div_one_sub_of_interval h0 (by linarith : 4 * SS < 1)
    refine le_trans hb ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨hsum, by linarith, le_trans hexp ?_⟩
  unfold eSum
  rw [hsR]
  have h2S : 2 * SS ≤ ∑' p : HeightOneSpectrum (𝓞 D.host.F), ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-((s : ℝ) - 1)) := by
    rw [hSdef, ← tsum_mul_left]
    refine hsum.mul_left 2 |>.tsum_le_tsum (fun p => ?_) hsum'
    have hN : (2 : ℝ) ≤ ((absNorm p.asIdeal : ℕ) : ℝ) := by exact_mod_cast two_le_absNorm p
    have hN0 : (0 : ℝ) < ((absNorm p.asIdeal : ℕ) : ℝ) := by linarith
    have e : ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-((s : ℝ) - 1)) =
        ((absNorm p.asIdeal : ℕ) : ℝ) * ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-(s : ℝ)) := by
      rw [show -((s : ℝ) - 1) = 1 + -(s : ℝ) by ring, Real.rpow_add hN0, Real.rpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right hN (by positivity)
  nlinarith
end Formalism.MainNotions.SchurRelationsDiscreteSeries
