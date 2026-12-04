-- Prove2me | solution 1 for GlobalTheory.DegAsm.sum_weights_per_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:25:28.579615+00:00
-- url     : https://prove2.me/submissions/1ed46808-98d1-4216-9361-c661122a6ad8

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_d0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfMulMem
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairScalarEqQuotIdealsNormLeStatement
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_65.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometryStatement
import Definitions.hex_5b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormUniqueUpToUnipotentStatement
import Definitions.hex_28.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedBlockAntidiagWithLeadingMinorsEncardLeStatement
import Definitions.hex_30.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolPos
import Definitions.hex_71.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumWeightsInequivalentHermFrameTermsLeStatement
import Definitions.hex_70.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumInvariantUnderUnipotentStatement
import Definitions.hex_c5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFrameVectorMemCommonSubspace
import Theorems.hex_2a.hex_f6.Thm_GlobalTheory_DegAsm_PerDat_sum_le_of_fibres
import Theorems.hex_11.hex_aa.Thm_GlobalTheory_DegAsm_PerDat_Carr_trans
import Theorems.hex_dc.hex_b4.Thm_GlobalTheory_DegAsm_PerDat_one_class
import Theorems.hex_54.hex_fe.Thm_GlobalTheory_DegAsm_PerDat_sqM_shape
import Theorems.hex_42.hex_2f.Thm_GlobalTheory_DegAsm_PerDat_pairM_eq
import Theorems.hex_a2.hex_16.Thm_GlobalTheory_DegAsm_AdaptInv_dl_eq
import Theorems.hex_f5.hex_2d.Thm_GlobalTheory_DegAsm_FixedForm_main
import Theorems.hex_06.hex_cf.Thm_GlobalTheory_DegAsm_NFUnique_Cmp_symm
import Theorems.hex_1b.hex_a0.Thm_GlobalTheory_DegAsm_NFUnique_main
import Theorems.hex_4e.hex_be.Thm_GlobalTheory_DegAsm_WeightInf_main
import Theorems.hex_5e.hex_6a.Thm_GlobalTheory_DegCnt_Compl_main
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_DegCnt_DelScale_main
import Theorems.hex_76.hex_ca.Thm_GlobalTheory_DegCnt_FixIdx_main
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_DegCnt_FlagDisc_main
import Theorems.hex_23.hex_65.Thm_GlobalTheory_DegCnt_GlueZ_main
import Theorems.hex_6e.hex_f5.Thm_GlobalTheory_DegCnt_InnerIndex_main
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_DegCnt_InnerLat_main
import Theorems.hex_31.hex_e4.Thm_GlobalTheory_DegCnt_Kill_main
import Theorems.hex_e3.hex_f9.Thm_GlobalTheory_DegCnt_NearCount_main
import Theorems.hex_82.hex_4a.Thm_GlobalTheory_DegCnt_NormOneCount_main
import Theorems.hex_f3.hex_6b.Thm_GlobalTheory_DegCnt_OmCount_main
import Theorems.hex_87.hex_77.Thm_GlobalTheory_DegCnt_PosJ_main
import Theorems.hex_ff.hex_21.Thm_GlobalTheory_DegCnt_PrimPerp_main
import Theorems.hex_8f.hex_8b.Thm_GlobalTheory_DegCnt_SplitIdx_main
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_DegCnt_SplitLift_main
import Theorems.hex_26.hex_74.Thm_GlobalTheory_DegCnt_StabInv_main
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_0d.hex_33.Thm_GlobalTheory_IntMulIntegral_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_OrbitDenom_main
import Theorems.hex_e5.hex_30.Thm_GlobalTheory_T_hermFramePair_scalar_eq_quot_ideals_norm_le
import Theorems.hex_13.hex_53.Thm_GlobalTheory_T_signedBlockAntidiag_with_leadingMinors_encard_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm
open PerDat
namespace GlobalTheory.DegAsm
theorem _root_.solution : ∀ (K V W : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (H : HermSpace K V) (HW : HermSpace K W) (e : W →ₗ[K] V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ), ∀ (F : FlagD H r) (𝔡 : Ideal (𝓞 K)) (g j T x : ℕ) (δ : ℕ → K) (Λ : Submodule (𝓞 K) V) (d : Submodule (𝓞 K) W × Submodule (𝓞 K) (W × W)) (Del Db : ℝ) (ι : Type) (s : Finset ι) (G : ι → FlagD H r), 1 ≤ g → 1 ≤ x → 1 ≤ Del → 1 ≤ Db → IsEmb F HW e → (∀ i ∈ s, ∃ N : NF H r, Adapt F (G i) 𝔡 N ∧ N.IsTerm g Λ ∧ N.j = j ∧ N.T = T ∧ N.Del = Del ∧ N.Db = Db ∧ N.gI g Λ = x) → (∀ i ∈ s, lab F (G i) j = δ ∧ datOf F (G i) e g Λ = d) → (∀ i ∈ s, ∀ i' ∈ s, FrEqv F Λ (G i) (G i') → i = i') → ∑ i ∈ s, omI F (G i) 𝔡 Λ ≤ datBd K (Module.finrank K W) r Del Db ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) x := by
  intro K V W _ _ _ _ _ _ _ _ _ _ _ _ _ H HW e hK r F 𝔡 g j T x δ Λ d Del Db ι s G hg hx hDel hDb he hN hd hinj
  have hDel0 : 0 < Del := by linarith
  have hDb0 : 0 < Db := by linarith
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₁, hi₁⟩
  · rw [Finset.sum_empty]; unfold datBd; positivity
  haveI : Nonempty (NF H r) := ⟨(hN i₁ hi₁).choose⟩
  choose! N hA ht hj hT hD hB hI using hN
  have hjr : j ≤ r := hj i₁ hi₁ ▸ (N i₁).j_le
  have hjr' : j ≤ r + 1 := by omega
  have c1 : ((s.image fun i => sqM (N i) j hjr').card : ℝ) ≤ 8 ^ r := by
    have h1 := GlobalTheory.T.signedBlockAntidiag_with_leadingMinors_encard_le K j δ
    have h2 := (Set.encard_le_encard (s := ((s.image fun i => sqM (N i) j hjr' : Finset _) : Set _)) ?_).trans h1
    · rw [Set.encard_coe_eq_coe_finsetCard] at h2
      have h3 : (s.image fun i => sqM (N i) j hjr').card ≤ 8 ^ j := by exact_mod_cast h2
      have h4 : 8 ^ j ≤ 8 ^ r := Nat.pow_le_pow_right (by norm_num) hjr
      exact_mod_cast h3.trans h4
    · intro P hP
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hP)
      refine ⟨sqM_shape _ _ _ (hj i hi), fun l hl => ?_⟩
      have hl' : l ≤ r + 1 := by omega
      rw [← (hd i hi).1, lab, dif_pos ⟨hl, hl'⟩, ← AdaptInv.dl_eq (hA i hi).2.1 (hA i hi).2.2]
      rfl
  have c2 : ((s.image fun i => (N i).c).card : ℝ) ≤ 8 * ((Formalism.HermitianLatticesTheory.fDeg K) : ℝ) ^ 2 * Del ^ (2 * (2 + cf K)) := by
    have h1 := GlobalTheory.DegCnt.NormOneCount.main K hK Del hDel
    have h2 := (ENat.toENNReal_le.2
      (Set.encard_le_encard (s := ((s.image fun i => (N i).c : Finset _) : Set _)) ?_)).trans h1
    · rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
      exact h2
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      refine ⟨(N i).c_norm, ?_⟩
      rw [← hD i hi]
      exact GlobalTheory.T.hermFramePair_scalar_eq_quot_ideals_norm_le K V H hK r (N i) g Λ hg (ht i hi)
  have c3 : ((s.image fun i => (sqM (N i) j hjr', (N i).c)).card : ℝ) ≤
      8 ^ r * (8 * ((Formalism.HermitianLatticesTheory.fDeg K) : ℝ) ^ 2 * Del ^ (2 * (2 + cf K))) := by
    have h1 : (s.image fun i => (sqM (N i) j hjr', (N i).c)).card ≤
        (s.image fun i => sqM (N i) j hjr').card * (s.image fun i => (N i).c).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card fun p hp => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hi⟩
    refine le_trans ?_ (mul_le_mul c1 c2 (by positivity) (by positivity))
    exact_mod_cast h1
  refine (sum_le_of_fibres s _ _ (((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) ^ 2 * ((Del / x) ^ ((Module.finrank K W : ℝ) / 2) *
      Del ^ (cf K + 2) * (Db * Del * (T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) ^ (10000 * (r + 1) ^ 3))) _ (by positivity) c3
      fun i₀ hi₀ => ?_).trans (le_of_eq ?_)
  · have := one_class (HW := HW) (e := e) hK
      (s.filter fun i => (sqM (N i) j hjr', (N i).c) = (sqM (N i₀) j hjr', (N i₀).c)) G N (G i₀) (N i₀) hg he
      (hA i₀ hi₀) (ht i₀ hi₀) (fun i hi => ?_)
      fun i hi i' hi' => hinj i (Finset.mem_filter.1 hi).1 i' (Finset.mem_filter.1 hi').1
    · rw [NF.NT, hT i₀ hi₀, hD i₀ hi₀, hB i₀ hi₀, hI i₀ hi₀] at this
      exact this
    · obtain ⟨hi, hk⟩ := Finset.mem_filter.1 hi
      obtain ⟨k1, k2⟩ := Prod.mk.inj hk
      refine ⟨hA i hi, ht i hi, (hj i₀ hi₀).trans (hj i hi).symm, k2.symm, (hT i₀ hi₀).trans (hT i hi).symm, ?_,
        (hd i hi).2.trans (hd i₀ hi₀).2.symm⟩
      rw [hj i₀ hi₀, hj i hi]
      exact pairM_eq k1.symm
  · unfold datBd
    rw [show 3 * cf K + 6 = 2 * (2 + cf K) + (cf K + 2) by ring, Real.rpow_add hDel0 (2 * (2 + cf K))]
    generalize (Db * Del * (T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) ^ (10000 * (r + 1) ^ 3) = y
    generalize Del ^ (2 * (2 + cf K)) = y₁
    generalize Del ^ (cf K + 2) = y₂
    generalize (Del / x) ^ ((Module.finrank K W : ℝ) / 2) = y₃
    ring
end GlobalTheory.DegAsm
