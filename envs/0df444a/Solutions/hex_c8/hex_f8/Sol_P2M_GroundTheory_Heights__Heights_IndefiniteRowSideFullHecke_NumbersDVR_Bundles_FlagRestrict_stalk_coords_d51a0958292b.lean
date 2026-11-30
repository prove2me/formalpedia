-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_stalk_coords_d51a0958292b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:58:06.345405+00:00
-- url     : https://prove2.me/submissions/a86d999b-29eb-4652-b526-77ff413d892c

import Mathlib
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Theorems.hex_7d.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_mseg_ne_zero_a629a2409ed5
import Theorems.hex_d0.hex_97.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_mem_locAlg_of_pow_mul_f4d41e92e85f
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_70.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_seg_ratio_83edc6986f35
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
variable (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) {f : Ω}
  (hf : f ∈ chartRing O (mseg x) s) (hf0 : rs x Q f ≠ 0) {b : Fin N → V}
  (hlat : ∀ e, (∃ n : ℕ, f ^ n • e ∈ B.lat s) ↔ ∃ a : Fin N → Ω,
    (∀ q, ∃ n : ℕ, f ^ n * a q ∈ chartRing O (mseg x) s) ∧ e = ∑ q, a q • b q)
include hPQ hs hf hf0 hlat
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution {m : V} (hm : m ∈ stalk O x Q B) :
    ∃ a : Fin N → Ω, (∀ q, a q ∈ locAlg x Q) ∧ m = ∑ q, a q • b q := by
  induction hm using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨F, G, hFG, t, ht, e, he, rfl⟩ := hv
    have hxt := mseg_ne_zero hPQ ht
    have hxs := mseg_ne_zero hPQ hs
    obtain ⟨k, hk⟩ := B.overlap t s hxt hxs e he
    obtain ⟨a, ha, hae⟩ := (hlat _).1 ⟨0, by simpa using hk⟩
    have ha' : ∀ q, a q ∈ locAlg x Q := fun q => by
      obtain ⟨n, hn⟩ := ha q
      exact mem_locAlg_of_pow_mul hPQ hs hf hf0 hn
    have hr : aeval x F / aeval x G * (mseg x s / mseg x t) ^ k ∈ locAlg x Q :=
      mul_mem (mem_locAlg hPQ hFG) (pow_mem (seg_ratio hPQ ht s).1 k)
    refine ⟨fun q => aeval x F / aeval x G * (mseg x s / mseg x t) ^ k * a q,
      fun q => mul_mem hr (ha' q), ?_⟩
    have he' : e = (mseg x s / mseg x t) ^ k • ∑ q, a q • b q := by
      rw [← hae, smul_smul, ← mul_pow, div_mul_div_comm, mul_comm (mseg x s), div_self (mul_ne_zero hxt hxs),
        one_pow, one_smul]
    rw [he', Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [smul_smul, mul_assoc]
  | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨a', ha', rfl⟩ := hv
    exact ⟨a + a', fun q => add_mem (ha q) (ha' q), by simp [add_smul, Finset.sum_add_distrib]⟩
  | neg u _ hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    exact ⟨-a, fun q => neg_mem (ha q), by simp [neg_smul, Finset.sum_neg_distrib]⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
