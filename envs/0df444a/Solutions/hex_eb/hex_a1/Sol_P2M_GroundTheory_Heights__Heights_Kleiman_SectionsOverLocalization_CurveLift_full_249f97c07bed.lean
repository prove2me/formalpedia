-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CurveLift_full_249f97c07bed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:17:01.88823+00:00
-- url     : https://prove2.me/submissions/61c070c1-b9de-4298-907b-2dc633b1bc0a

import Mathlib
import Definitions.hex_5a.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerSide
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Theorems.hex_ba.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mul_block_f05544e8d7c4
import Theorems.hex_8c.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_mIdealOver_iff_242511b4a22d
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_a5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_proof_a0f9d6421b8f
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055
import Theorems.hex_08.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_comap_mIdealOver_graph_b3578ed6a305
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_9c.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_graph_5ef908ec04a6
import Theorems.hex_a7.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_mem_twist_twistSys_iff_89a1717ba8b8
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace CurveLift
theorem _root_.solution : CurveLift.Statement := by
  intro k _ N Ω _ _ x Q n m s _hx hgen pp e hW
  have hpp := hW.isPrime
  obtain ⟨i, hXi⟩ := hW.relevant
  have hi : x i ≠ 0 := fun h0 => hXi (hW.le (by
    rw [Kleiman.mem_primeOf_of_isHomogeneous x (isHomogeneous_X k i), aeval_X, h0]))
  have hPt := Kleiman.PrimeFiltration.Point.proof k Ω N x pp hpp hW.homog hW.le i hi hXi

  obtain ⟨K', _, _, ψ, hker⟩ : ∃ (K' : Type) (_ : Field K') (_ : Algebra k K')
      (ψ : Kleiman.chartRing k x (Kleiman.singleChart hi) →ₐ[k] K'),
      RingHom.ker ψ = Kleiman.chartPrime pp hi := by
    have : (Kleiman.chartPrime pp hi).IsPrime := hPt.1
    refine ⟨FractionRing (Kleiman.chartRing k x (Kleiman.singleChart hi) ⧸ Kleiman.chartPrime pp hi),
      inferInstance, inferInstance,
      (IsScalarTower.toAlgHom k _ _).comp (Ideal.Quotient.mkₐ k (Kleiman.chartPrime pp hi)), ?_⟩
    ext a
    rw [RingHom.mem_ker]
    change algebraMap _ (FractionRing (Kleiman.chartRing k x (Kleiman.singleChart hi) ⧸ Kleiman.chartPrime pp hi))
      (Ideal.Quotient.mk (Kleiman.chartPrime pp hi) a) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hy : Kleiman.primeOf (S := k) (fun a => ψ (Kleiman.ratio hi a)) = pp := hPt.2 K' ψ hker

  have hiI : i ∈ (Kleiman.singleChart hi).1 := Finset.mem_singleton_self i
  let g : Fin m → Ω := fun b => x i ^ (-n) * s b
  have hgQ : Submodule.span (Kleiman.chartRing k x (Kleiman.singleChart hi)) (Set.range g) =
      Q.sub (Kleiman.singleChart hi) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      have hb : s b ∈ (Q.twist (Kleiman.twistSys k x n)).sub (Kleiman.singleChart hi) := by
        rw [← hgen]; exact Submodule.subset_span ⟨b, rfl⟩
      obtain ⟨y, hy, hyb⟩ := (TranslateEq.mem_twist_twistSys_iff Q.toSubSystem n _ hiI (s b)).mp hb
      have : g b = y := by
        simp only [g, hyb, smul_eq_mul, zpow_neg]
        field_simp
      rw [SetLike.mem_coe, this]
      exact hy
    · intro y hy
      have hy' : x i ^ n * y ∈ Submodule.span (Kleiman.chartRing k x (Kleiman.singleChart hi)) (Set.range s) := by
        rw [hgen]
        exact (TranslateEq.mem_twist_twistSys_iff Q.toSubSystem n _ hiI _).mpr ⟨y, hy, rfl⟩
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy'
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨a, ?_⟩
      simp only [g, Subalgebra.smul_def, smul_eq_mul] at ha ⊢
      have : ∑ b, (a b : Ω) * (x i ^ (-n) * s b) = x i ^ (-n) * ∑ b, (a b : Ω) * s b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [this, ha, zpow_neg]
      field_simp

  obtain ⟨Q', hQQ⟩ := Q.invertible (Kleiman.singleChart hi)
  rw [← hgQ] at hQQ
  have hone : (1 : Ω) ∈ Submodule.span (Kleiman.chartRing k x (Kleiman.singleChart hi)) (Set.range g) * Q' := by
    rw [hQQ]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  obtain ⟨w, hwQ, hsum⟩ : ∃ w : Fin m → Ω, (∀ b, w b ∈ Q') ∧ ∑ b, g b * w b = 1 := by
    refine Submodule.mul_induction_on
      (C := fun z => ∃ w : Fin m → Ω, (∀ b, w b ∈ Q') ∧ ∑ b, g b * w b = z) hone ?_ ?_
    · intro q hq q' hq'
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hq
      refine ⟨fun b => (a b : Ω) * q', fun b => Q'.smul_mem (a b) hq', ?_⟩
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul]
      ring
    · rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
      refine ⟨w + w', fun b => Q'.add_mem (hw b) (hw' b), ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by simp [mul_add]
  have hgA : ∀ a b, g a * w b ∈ Kleiman.chartRing k x (Kleiman.singleChart hi) := by
    intro a b
    have h := Submodule.mul_mem_mul
      (Submodule.subset_span ⟨a, rfl⟩ : g a ∈ Submodule.span (Kleiman.chartRing k x (Kleiman.singleChart hi))
        (Set.range g)) (hwQ b)
    rw [hQQ, Submodule.mem_one] at h
    obtain ⟨z, hz⟩ := h
    rw [← hz]
    exact z.2

  obtain ⟨j0, hj0⟩ : ∃ j0, ψ ⟨g j0 * w j0, hgA j0 j0⟩ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : (1 : Kleiman.chartRing k x (Kleiman.singleChart hi)) = ∑ j, ⟨g j * w j, hgA j j⟩ :=
      Subtype.ext (by simp [hsum])
    have h2 := congrArg ψ h1
    rw [map_one, map_sum] at h2
    simp [hcon] at h2
  let t : Fin m → K' := fun b => ψ ⟨g b * w j0, hgA b j0⟩
  refine ⟨mIdealOver k (graphVec (fun a => ψ (Kleiman.ratio hi a)) t),
    isMultiProjPrime_mIdealOver_graph _ _ ⟨i, ?_⟩ ⟨j0, hj0⟩, ?_, by rw [comap_mIdealOver_graph, hy]⟩
  · have : Kleiman.ratio (S := k) hi i = 1 := Subtype.ext (div_self hi)
    rw [this, map_one]
    exact one_ne_zero
  · intro f hf
    rw [mem_mIdealOver_iff] at hf ⊢
    intro b
    have hfb := weightedHomogeneousComponent_isWeightedHomogeneous (w := NumbersDVR.blockWeight (graphIdx N m)) b f
    let u : (Σ c, graphIdx N m c) → Kleiman.chartRing k x (Kleiman.singleChart hi) := fun p =>
      match p with
      | ⟨Sum.inl (), a⟩ => Kleiman.ratio hi a
      | ⟨Sum.inr (), c⟩ => ⟨g c * w j0, hgA c j0⟩
    have hu : (fun p => (u p : Ω)) = fun p => graphVec x s p *
        (Sum.elim (fun _ : Unit => (x i)⁻¹) (fun _ : Unit => x i ^ (-n) * w j0)) p.1 := by
      funext p
      rcases p with ⟨⟨⟩ | ⟨⟩, a⟩
      · change x a / x i = x a * (x i)⁻¹
        rw [div_eq_mul_inv]
      · change x i ^ (-n) * s a * w j0 = s a * (x i ^ (-n) * w j0)
        ring
    have h0 : aeval u (weightedHomogeneousComponent (NumbersDVR.blockWeight (graphIdx N m)) b f) = 0 := by
      apply Subtype.ext
      change (Kleiman.chartRing k x (Kleiman.singleChart hi)).val (aeval u _) = 0
      rw [comp_aeval_apply]
      change aeval (fun p => (u p : Ω)) _ = 0
      rw [hu, aeval_mul_block _ _ b _ hfb, hf b, zero_mul]
    have hψu : (fun p => ψ (u p)) = graphVec (fun a => ψ (Kleiman.ratio hi a)) t := by
      funext p
      rcases p with ⟨⟨⟩ | ⟨⟩, a⟩ <;> rfl
    rw [← hψu, ← comp_aeval_apply, h0, map_zero]
end CurveLift
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
