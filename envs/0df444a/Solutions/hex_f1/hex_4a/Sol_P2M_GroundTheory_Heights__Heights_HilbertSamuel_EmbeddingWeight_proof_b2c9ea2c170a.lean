-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_proof_b2c9ea2c170a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:25:48.963023+00:00
-- url     : https://prove2.me/submissions/a129cdde-58c8-4ef1-97a6-cc230ff0c803

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Theorems.hex_aa.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_projPt_smul_861c540a0cd2
import Theorems.hex_db.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_smul_315b58f8e539
import Theorems.hex_b7.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_conjVec_eb490ac5eebe
import Theorems.hex_74.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isOpen_blockNonzero_9f7c3deacefa
import Theorems.hex_d1.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_mem_blockNonzero_a81e138086ce
import Theorems.hex_d4.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_contDiff_conjVec_d3f304448c02
import Theorems.hex_0f.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_contDiffOn_projPt_c67ad8a29b9b
import Theorems.hex_43.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_of_projPt_eq_81c1b614f963
import Theorems.hex_fc.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_mem_mcPts_be8b1f907d35
import Theorems.hex_56.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_liesOver_conjVec_75e82a0659ef
import Theorems.hex_74.hex_39.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_liesOver_smul_cca57ce347ba
import Theorems.hex_43.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isClosed_liesOver_3b3bd6917398
import Theorems.hex_14.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isClosed_zeros_47f6b0ad0fc5
import Theorems.hex_fb.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isCompact_sphere_fe5c7cb324d2
import Theorems.hex_19.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_sphere_77974e0aaa00
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set ComplexConjugate Manifold
noncomputable section
open EmbeddingWeight
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace EmbeddingWeight
theorem _root_.solution : EmbeddingWeight.Statement := by
  intro K _ ι _ Ω _ F _ _ _ y Λ hpos hconjΛ huniq
  classical
  let S : (F →+* ℂ) → Set ((Σ k, ι k) → ℂ) := fun sg =>
    {z | z ∈ mcPts (mCoordIdeal y) ∧ LiesOver y sg z}
  let C : (F →+* ℂ) → Set ((Σ k, ι k × ι k) → ℂ) := fun sg => projPt '' S sg
  have hSmul : ∀ sg z (c : K → ℂ), (∀ k, c k ≠ 0) → z ∈ S sg → (fun p => c p.1 * z p) ∈ S sg :=
    fun sg z c hc hz => ⟨mcPts_smul (CoordinateConeArithVar.isMultiHomogIdeal y) c hc hz.1,
      liesOver_smul hz.2 c⟩
  have hC : ∀ sg, IsCompact (C sg) := by
    intro sg
    have hK : IsCompact (S sg ∩ {z | ∀ k, blockNormSq z k = 1}) := by
      refine isCompact_sphere.of_isClosed_subset ?_ inter_subset_right
      have : S sg ∩ {z | ∀ k, blockNormSq z k = 1} =
          ({z | ∀ f ∈ mCoordIdeal y, eval z (map (Int.castRingHom ℂ) f) = 0} ∩
            {z | LiesOver y sg z}) ∩ {z | ∀ k, blockNormSq z k = 1} := by
        ext z
        simp only [S, mcPts, mem_inter_iff, mem_setOf_eq]
        constructor
        · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩
          exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨⟨fun k => ?_, h1⟩, h2⟩, h3⟩
          by_contra hcon
          push_neg at hcon
          have := h3 k
          simp [blockNormSq, hcon] at this
      rw [this]
      exact ((isClosed_zeros _).inter (isClosed_liesOver y sg)).inter
        isCompact_sphere.isClosed
    have heq : C sg = projPt '' (S sg ∩ {z | ∀ k, blockNormSq z k = 1}) := by
      refine Subset.antisymm ?_ (image_mono inter_subset_left)
      rintro e ⟨z, hz, rfl⟩
      obtain ⟨c, hc, hc1⟩ := exists_smul_sphere hz.1.1
      exact ⟨_, ⟨hSmul sg z c hc hz, hc1⟩, projPt_smul c hc z⟩
    rw [heq]
    exact hK.image_of_continuousOn (contDiffOn_projPt.continuousOn.mono fun z hz => hz.1.1.1)
  have hdisj : ∀ sg tg, sg ≠ tg → Disjoint (C sg) (C tg) := by
    intro sg tg hne
    rw [Set.disjoint_left]
    rintro e ⟨z, ⟨hzP, hzs⟩, rfl⟩ ⟨w, ⟨hwP, hwt⟩, hw⟩
    obtain ⟨c, hc, rfl⟩ := exists_smul_of_projPt_eq hzP.1 hwP.1 hw.symm
    exact hne ((huniq _ hwP).unique (liesOver_smul hzs c) hwt)
  have hsep : ∀ sg, ∃ χ : ((Σ k, ι k × ι k) → ℂ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
      (∀ᶠ e in 𝓝ˢ (⋃ tg ∈ Finset.univ.erase sg, C tg), χ e = 0) ∧
      (∀ᶠ e in 𝓝ˢ (C sg), χ e = 1) := by
    intro sg
    obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
      𝓘(ℝ, (Σ k, ι k × ι k) → ℂ) (n := ⊤)
      (isClosed_biUnion_finset fun tg _ => (hC tg).isClosed) (hC sg).isClosed
      (Set.disjoint_iUnion₂_left.2 fun tg htg => hdisj tg sg (Finset.ne_of_mem_erase htg))
    exact ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, h0, h1⟩
  choose χ hχs hχ0 hχ1 using hsep
  let g : ((Σ k, ι k × ι k) → ℂ) → ℝ := fun e => ∑ sg, Real.log (Λ sg) * χ sg e
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    ContDiff.sum fun sg _ => contDiff_const.mul (hχs sg)

  have hloc : ∀ sg, ∀ e ∈ C sg, ∀ᶠ e' in 𝓝 e, g e' = Real.log (Λ sg) := by
    intro sg e he
    have : ∀ tg, ∀ᶠ e' in 𝓝 e, χ tg e' = if tg = sg then 1 else 0 := by
      intro tg
      by_cases htg : tg = sg
      · subst htg
        simpa using (hχ1 tg).filter_mono (nhds_le_nhdsSet he)
      · simp only [htg, if_false]
        exact (hχ0 tg).filter_mono (nhds_le_nhdsSet
          (Set.mem_iUnion₂.2 ⟨sg, Finset.mem_erase.2 ⟨Ne.symm htg, Finset.mem_univ _⟩, he⟩))
    filter_upwards [Filter.eventually_all.2 this] with e' he'
    simp only [g, he', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  let u : ((Σ k, ι k) → ℂ) → ℝ := fun z => (g (projPt z) + g (projPt (conjVec z))) / 2
  have hu_smul : ∀ (c : K → ℂ) z, (∀ k, c k ≠ 0) →
      (fun z => -u z) (fun p => c p.1 * z p) = (fun z => -u z) z := by
    intro c z hc
    have h2 : projPt (conjVec (fun p => c p.1 * z p)) = projPt (conjVec z) := by
      rw [conjVec_smul]
      exact projPt_smul (fun k => conj (c k)) (fun k => (map_ne_zero _).2 (hc k)) _
    simp only [u, projPt_smul c hc, h2]
  refine ⟨HermLine.ofWeight (fun z => -u z) hu_smul, rfl, ?_, ?_, ?_⟩
  · have h1 := hg.comp_contDiffOn (contDiffOn_projPt (ι := ι))
    have h2 := hg.comp_contDiffOn ((contDiffOn_projPt (ι := ι)).comp contDiff_conjVec.contDiffOn
      fun z hz => conjVec_mem_blockNonzero hz)
    have hu := ((h1.add h2).div_const (2 : ℝ)).neg.neg
    exact Real.contDiff_exp.comp_contDiffOn hu
  · intro z
    change Real.exp (-(-u (conjVec z))) = Real.exp (-(-u z))
    simp only [u, conjVec_conjVec, add_comm]
  · intro z hz sg hsg
    have hzC : projPt z ∈ C sg := ⟨z, ⟨hz, hsg⟩, rfl⟩
    have hzC' : projPt (conjVec z) ∈ C (NumberField.ComplexEmbedding.conjugate sg) :=
      ⟨conjVec z, ⟨conjVec_mem_mcPts hz, liesOver_conjVec hsg⟩, rfl⟩
    have hcont : ContinuousAt projPt z :=
      contDiffOn_projPt.continuousOn.continuousAt (isOpen_blockNonzero.mem_nhds hz.1)
    have hcont' : ContinuousAt (fun w => projPt (conjVec w)) z :=
      (contDiffOn_projPt.continuousOn.continuousAt
        (isOpen_blockNonzero.mem_nhds (conjVec_mem_blockNonzero hz.1))).comp
        contDiff_conjVec.continuous.continuousAt
    filter_upwards [Filter.Tendsto.eventually hcont (hloc sg _ hzC),
      Filter.Tendsto.eventually hcont' (hloc _ _ hzC')] with w hw1 hw2
    change Real.exp (-(-u w)) = Λ sg
    simp only [u, hw1, hw2, hconjΛ, neg_neg, add_self_div_two, Real.exp_log (hpos sg)]
end EmbeddingWeight
end GroundTheory.Heights₂.Heights.HilbertSamuel
