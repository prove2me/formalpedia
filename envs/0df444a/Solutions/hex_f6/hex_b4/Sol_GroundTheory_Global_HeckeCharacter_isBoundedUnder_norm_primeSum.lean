-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:18:58.924872+00:00
-- url     : https://prove2.me/submissions/1342a93b-8dcb-4005-9060-770930a059d3

import Mathlib
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Theorems.hex_26.hex_89.Thm_GroundTheory_Global_HeckeCharacter_norm_coeffTerm_asIdeal_le
import Theorems.hex_f9.hex_38.Thm_GroundTheory_Global_HeckeCharacter_norm_coeffTerm_asIdeal_le_half
import Theorems.hex_38.hex_ee.Thm_GroundTheory_Global_HeckeCharacter_summable_norm_coeffTerm_asIdeal
import Theorems.hex_72.hex_89.Thm_GroundTheory_Global_HeckeCharacter_exists_tendsto_primeLogSum
import Theorems.hex_72.hex_d8.Thm_GroundTheory_Global_one_lt_absNorm_asIdeal
import Theorems.hex_a6.hex_28.Thm_GroundTheory_Global_summable_absNorm_rpow_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Set
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {L₁ : ℂ} (hL₁ : L₁ ≠ 0)
    (hL : Tendsto (fun s : ℝ ↦ χ.LFunction s) (𝓝[>] 1) (𝓝 L₁)) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 1) fun s ↦ ‖χ.primeSum s‖ := by
  obtain ⟨c, hc⟩ := χ.exists_tendsto_primeLogSum hL₁ hL
  have hB : Summable fun v : HeightOneSpectrum (𝓞 K) ↦
      ((Ideal.absNorm v.asIdeal : ℝ) ^ (2 : ℝ))⁻¹ :=
    (summable_absNorm_rpow_inv (K := K) one_lt_two).comp_injective
      fun _ _ h ↦ HeightOneSpectrum.ext h
  set B := ∑' v : HeightOneSpectrum (𝓞 K), ((Ideal.absNorm v.asIdeal : ℝ) ^ (2 : ℝ))⁻¹
  have hnear : ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖χ.primeLogSum s‖ ≤ ‖c‖ + 1 := by
    filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with s hs using hs.le
  refine isBoundedUnder_of_eventually_le (a := ‖c‖ + 1 + B) ?_
  filter_upwards [hnear, self_mem_nhdsWithin] with s hs hs1
  have hs1' : (1 : ℝ) < s := hs1
  have hdiff : ‖χ.primeLogSum s - χ.primeSum s‖ ≤ B := by
    have hP : Summable fun v : HeightOneSpectrum (𝓞 K) ↦ χ.coeffTerm (s : ℂ) v.asIdeal :=
      Summable.of_norm (χ.summable_norm_coeffTerm_asIdeal hs1')
    have hF : Summable fun v : HeightOneSpectrum (𝓞 K) ↦
        -Complex.log (1 - χ.coeffTerm (s : ℂ) v.asIdeal) := by
      refine Summable.of_norm_bounded ((χ.summable_norm_coeffTerm_asIdeal hs1').mul_left (3 / 2))
        fun v ↦ ?_
      rw [norm_neg, sub_eq_add_neg]
      refine (norm_log_one_add_half_le_self
        (by rw [norm_neg]; exact χ.norm_coeffTerm_asIdeal_le_half hs1'.le v)).trans ?_
      rw [norm_neg]
    rw [primeLogSum, primeSum, ← hF.tsum_sub hP]
    refine tsum_of_norm_bounded hB.hasSum fun v ↦ ?_
    set a := χ.coeffTerm (s : ℂ) v.asIdeal
    have ha := χ.norm_coeffTerm_asIdeal_le_half hs1'.le v
    have ha' := χ.norm_coeffTerm_asIdeal_le hs1'.le v
    have e : -Complex.log (1 - a) - a = -(Complex.log (1 + -a) - -a) := by
      rw [sub_eq_add_neg 1 a]
      ring
    rw [e, norm_neg]
    refine (norm_log_one_add_sub_self_le (by rw [norm_neg]; linarith)).trans ?_
    rw [norm_neg]
    have ht0 : 0 ≤ ‖a‖ := norm_nonneg _
    have hinv : (1 - ‖a‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have hN0 : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast one_pos.trans (one_lt_absNorm_asIdeal v)
    calc ‖a‖ ^ 2 * (1 - ‖a‖)⁻¹ / 2 ≤ ‖a‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖a‖ ^ 2 := by ring
      _ ≤ ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ 2 := by gcongr
      _ = ((Ideal.absNorm v.asIdeal : ℝ) ^ (2 : ℝ))⁻¹ := by rw [Real.rpow_two, inv_pow]
  calc ‖χ.primeSum s‖ = ‖χ.primeLogSum s - (χ.primeLogSum s - χ.primeSum s)‖ := by
        rw [sub_sub_cancel]
    _ ≤ ‖χ.primeLogSum s‖ + ‖χ.primeLogSum s - χ.primeSum s‖ := norm_sub_le _ _
    _ ≤ ‖c‖ + 1 + B := add_le_add hs hdiff
end GroundTheory.Global.HeckeCharacter
