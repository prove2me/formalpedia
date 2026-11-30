-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelOfBlockGen_proof_527e2fa3c2e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:43:09.512759+00:00
-- url     : https://prove2.me/submissions/53d919b8-e0ed-4b18-a8b3-329eb0e76839

import Mathlib
import Definitions.hex_27.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherLast
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_43.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ProdNotMemPrimeOfForall
import Theorems.hex_a7.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_notMem_prime_of_forall_7797dcc2a95a
import Theorems.hex_d5.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_blockRing_between_6bd553b7c6f9
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_27.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_isPrime_locIn_eq_56c8b67fc81f
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_03.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_powMulMem_d6aee0d3a73b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelOfBlockGen
theorem _root_.solution : ModelOfBlockGen.Statement := by
  intro S _ K _ _ ι _ Ω _ _ y k₀ hy hBG
  refine ⟨hy, ?_⟩
  show IndefiniteRowSideFullHecke.Kleiman2.modelPts S y = IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀))
  ext z
  constructor
  · rintro ⟨c, hc, P, hP, rfl⟩
    choose w hw hsum using hBG (c k₀) (hc k₀)
    have hAc : ∀ k b, y ⟨k, c k⟩ * w k b ∈ chartRingOver S y c := fun k b =>
      (blockRing_between y k₀ (c k₀) c rfl hc w hw c).1 (hw k (c k) b)
    have hb : ∀ k, ∃ b, (⟨_, hAc k b⟩ : chartRingOver S y c) ∉ P := by
      intro k
      by_contra h
      push Not at h
      apply hP.ne_top
      rw [Ideal.eq_top_iff_one]
      have hk := hc k
      have h1 : (1 : chartRingOver S y c) = ∑ b, (⟨y ⟨k, b⟩ / y ⟨k, c k⟩,
          Algebra.subset_adjoin ⟨⟨k, b⟩, rfl⟩⟩ : chartRingOver S y c) * ⟨_, hAc k b⟩ := by
        apply Subtype.ext
        simp only [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
        rw [← hsum k]
        refine Finset.sum_congr rfl fun b _ => ?_
        field_simp
      rw [h1]
      exact Ideal.sum_mem _ fun b _ => P.mul_mem_left _ (h b)
    choose b hb using hb
    obtain ⟨hAB, hle⟩ := blockRing_between y k₀ (c k₀) c rfl hc w hw b
    have heP := prod_notMem_prime_of_forall hP (fun k => y ⟨k, c k⟩ * w k (b k)) (fun k => hAc k (b k)) hb
    have hP' : (P.comap (Subalgebra.inclusion hAB)).IsPrime := Ideal.comap_isPrime _ _
    exact ⟨fun _ => c k₀, fun _ => hc k₀, _, hP',
      locIn_eq_of_le_powMulMem hAB (prod_mem fun k _ => hw k (c k) (b k)) hle P hP heP⟩
  · rintro ⟨c₀, hc₀, p, hp, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, c₀ = fun _ => j := ⟨c₀ (), funext fun _ => rfl⟩
    have hj : y ⟨k₀, j⟩ ≠ 0 := hc₀ ()
    choose w hw hsum using hBG j hj
    let A := chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => j)
    have hd : ∀ k, ∃ d, (⟨_, hw k d d⟩ : A) ∉ p := by
      intro k
      by_contra h
      push Not at h
      apply hp.ne_top
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : A) = ∑ b, (⟨_, hw k b b⟩ : A) := by
        apply Subtype.ext
        simp only [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum]
        exact (hsum k).symm
      rw [h1]
      exact Ideal.sum_mem _ fun b _ => h b
    choose d hd using hd
    obtain ⟨b₀, hb₀⟩ : ∃ b, (⟨_, hw k₀ j b⟩ : A) ∉ p := by
      by_contra h
      push Not at h
      apply hp.ne_top
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : A) = ∑ b, (⟨y ⟨k₀, b⟩ / y ⟨k₀, j⟩, Algebra.subset_adjoin ⟨⟨(), b⟩, rfl⟩⟩ : A) *
          ⟨_, hw k₀ j b⟩ := by
        apply Subtype.ext
        simp only [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
        rw [← hsum k₀]
        refine Finset.sum_congr rfl fun b _ => ?_
        field_simp
      rw [h1]
      exact Ideal.sum_mem _ fun b _ => p.mul_mem_left _ (h b)
    let c : ∀ k, ι k := Function.update d k₀ j
    let b : ∀ k, ι k := Function.update d k₀ b₀
    have hcb : ∀ k, (⟨_, hw k (c k) (b k)⟩ : A) ∉ p := by
      intro k
      by_cases hk : k = k₀
      · subst k
        have h : (⟨_, hw k₀ (c k₀) (b k₀)⟩ : A) = ⟨_, hw k₀ j b₀⟩ := Subtype.ext (by simp [c, b])
        rw [h]
        exact hb₀
      · have h : (⟨_, hw k (c k) (b k)⟩ : A) = ⟨_, hw k (d k) (d k)⟩ :=
          Subtype.ext (by simp [c, b, Function.update_of_ne hk])
        rw [h]
        exact hd k
    have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
      intro k h0
      apply hcb k
      have h : (⟨_, hw k (c k) (b k)⟩ : A) = 0 := Subtype.ext (by simp [h0])
      rw [h]
      exact p.zero_mem
    obtain ⟨hAB, hle⟩ := blockRing_between y k₀ j c (by simp [c]) hc w hw b
    have hep := prod_notMem_prime_of_forall hp (fun k => y ⟨k, c k⟩ * w k (b k)) (fun k => hw k (c k) (b k)) hcb
    obtain ⟨P, hP, hPeq⟩ := exists_isPrime_locIn_eq hAB _ hle p hp hep
    exact ⟨c, hc, P, hP, hPeq.symm⟩
end ModelOfBlockGen
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
