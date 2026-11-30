-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.K.adUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:52:45.723984+00:00
-- url     : https://prove2.me/submissions/430f3c2b-02a8-4bf0-8cac-d8caa61f6059

import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_50.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdUnique
import Theorems.hex_db.hex_2f.Thm_GroundTheory_Automorphic_AdelicGLn_denseRange_algebraMap_finiteAdeleRing
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


section
open NumberField IsDedekindDomain GroundTheory.Automorphic GroundTheory.Automorphic.Reduction Formalism.L2.Host
section SlopeTestRemainingChoices
open Filter Topology
variable {K : Type} [Field K] [NumberField K]
private theorem continuous_zf : Continuous (zf (K := K)) :=
  (continuous_const.prodMk continuous_id :
    Continuous fun y : FiniteAdeleRing (𝓞 K) K => ((0, y) : InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))
private theorem continuous_zi : Continuous (zi (K := K)) :=
  (continuous_id.prodMk continuous_const :
    Continuous fun y : InfiniteAdeleRing K => ((y, 0) : InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))
omit [NumberField K] in
private theorem norm_nat (w : InfinitePlace K) (n : ℕ) : ‖(n : w.Completion)‖ = n := by
  rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), map_natCast,
    Complex.norm_natCast]
private theorem inf_kill (w : InfinitePlace K) (f : AdeleRing (𝓞 K) K →+* w.Completion) (hf : Continuous f) :
    f (zf 1) = 0 := by
  obtain ⟨C, hC⟩ :=
    ((GroundTheory.Global.isCompact_integralFiniteAdeles K).image (hf.comp continuous_zf)).isBounded.exists_norm_le
  by_contra h0
  have hp : 0 < ‖f (zf 1)‖ := norm_pos_iff.2 h0
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖f (zf 1)‖)
  have h2 := hC _ ⟨(n : FiniteAdeleRing (𝓞 K) K), natCast_mem _ n, rfl⟩
  have e : zf (n : FiniteAdeleRing (𝓞 K) K) = (n : AdeleRing (𝓞 K) K) * zf 1 :=
    Prod.ext (mul_zero _).symm (mul_one _).symm
  rw [Function.comp_apply, e, map_mul, map_natCast, norm_mul, norm_nat] at h2
  rw [div_lt_iff₀ hp] at hn
  linarith
private theorem fin_kill (v : HeightOneSpectrum (𝓞 K)) (f : AdeleRing (𝓞 K) K →+* v.adicCompletion K)
    (hf : Continuous f) : f (zi 1) = 0 := by
  let a : ℕ → InfiniteAdeleRing K := fun n w => ((n + 1 : ℕ) : w.Completion)⁻¹
  have ha : Tendsto a atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun w => ?_
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [a, norm_inv, norm_nat]
    exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n => ‖f (zi (a n))‖) atTop (𝓝 0) := by
    have := ((hf.comp continuous_zi).tendsto 0).comp ha
    have e : (f ∘ zi) 0 = 0 := map_zero f
    rw [e] at this
    exact tendsto_zero_iff_norm_tendsto_zero.1 this
  have h2 : ∀ n, ‖f (zi 1)‖ ≤ ‖f (zi (a n))‖ := fun n => by
    have e : zi (1 : InfiniteAdeleRing K) = ((n + 1 : ℕ) : AdeleRing (𝓞 K) K) * zi (a n) := by
      refine Prod.ext (funext fun w => ?_) (mul_zero _).symm
      have h0 : ((n + 1 : ℕ) : w.Completion) ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_nat]
        positivity
      exact (mul_inv_cancel₀ h0).symm
    have hn : ‖((n + 1 : ℕ) : v.adicCompletion K)‖ ≤ 1 :=
      Valued.toNormedField.norm_le_one_iff.2 (natCast_mem (v.adicCompletionIntegers K) (n + 1))
    rw [e, map_mul, map_natCast, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  exact norm_le_zero_iff.1 (ge_of_tendsto' h1 h2)
private theorem map_idem (s : AdeleRing (𝓞 K) K →+* AdeleRing (𝓞 K) K) (hs : Continuous s) :
    s (zi 1) = zi 1 ∧ s (zf 1) = zf 1 := by
  have h1 : (s (zi 1)).2 = 0 := FiniteAdeleRing.ext _ fun v =>
    fin_kill v (((RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)).comp s)
      (((RestrictedProduct.continuous_eval v).comp continuous_snd).comp hs)
  have h2 : (s (zf 1)).1 = 0 := funext fun w =>
    inf_kill w (((Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) w).comp (RingHom.fst _ _)).comp s)
      (((continuous_apply w).comp continuous_fst).comp hs)
  have e : zi 1 + zf 1 = (1 : AdeleRing (𝓞 K) K) := Prod.ext (add_zero _) (zero_add _)
  have h3 : s (zi 1) + s (zf 1) = 1 := by rw [← map_add, e, map_one]
  have h4 : (s (zi 1)).1 + (s (zf 1)).1 = 1 := congrArg Prod.fst h3
  have h5 : (s (zi 1)).2 + (s (zf 1)).2 = 1 := congrArg Prod.snd h3
  rw [h2, add_zero] at h4
  rw [h1, zero_add] at h5
  exact ⟨Prod.ext h4 h1, Prod.ext h2 h5⟩
private theorem ext_of_field (s t : AdeleRing (𝓞 K) K →+* AdeleRing (𝓞 K) K) (hs : Continuous s)
    (ht : Continuous t) (h : ∀ x : K, s (algebraMap K _ x) = t (algebraMap K _ x)) : s = t := by
  have : T2Space (InfiniteAdeleRing K) := inferInstanceAs (T2Space ((v : InfinitePlace K) → v.Completion))
  have : T2Space (FiniteAdeleRing (𝓞 K) K) := inferInstance
  have : T2Space (AdeleRing (𝓞 K) K) :=
    inferInstanceAs (T2Space (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))
  have hi : s ∘ zi = t ∘ zi := (InfiniteAdeleRing.denseRange_algebraMap K).equalizer
    (hs.comp continuous_zi) (ht.comp continuous_zi) (funext fun k => by
      have e : zi (algebraMap K (InfiniteAdeleRing K) k) = algebraMap K (AdeleRing (𝓞 K) K) k * zi 1 :=
        Prod.ext (mul_one _).symm (mul_zero _).symm
      simp only [Function.comp_apply]
      rw [e, map_mul, map_mul, h, (map_idem s hs).1, (map_idem t ht).1])
  have hf : s ∘ zf = t ∘ zf := (GroundTheory.Automorphic.AdelicGLn.denseRange_algebraMap_finiteAdeleRing K).equalizer
    (hs.comp continuous_zf) (ht.comp continuous_zf) (funext fun k => by
      have e : zf (algebraMap K (FiniteAdeleRing (𝓞 K) K) k) = algebraMap K (AdeleRing (𝓞 K) K) k * zf 1 :=
        Prod.ext (mul_zero _).symm (mul_one _).symm
      simp only [Function.comp_apply]
      rw [e, map_mul, map_mul, h, (map_idem s hs).2, (map_idem t ht).2])
  refine RingHom.ext fun x => ?_
  have e : x = zi x.1 + zf x.2 := Prod.ext (add_zero _).symm (zero_add _).symm
  rw [e, map_add, map_add]
  exact congrArg₂ (· + ·) (congrFun hi x.1) (congrFun hf x.2)
private theorem adMap_algebraMap (σ : K ≃+* K) (x : K) :
    CT.adMap σ (algebraMap K _ x) = algebraMap K _ (σ x) := by
  apply Prod.ext
  · funext u
    exact CT.infEquiv_algebraMap σ u x
  · apply RestrictedProduct.ext
    intro v
    show (CT.compEquiv σ.symm v).symm (algebraMap K ((CT.plMap σ.symm v).adicCompletion K) x) = _
    have h := CT.compEquiv_symm_algebraMap σ.symm v (σ x)
    rw [RingEquiv.symm_apply_apply] at h
    exact h
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Automorphic GroundTheory.Automorphic.Reduction Formalism.L2.Host
namespace UpperTheory.ConvolutionTheory.K
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃+* K) (s : AdeleRing (𝓞 K) K →+* AdeleRing (𝓞 K) K), Continuous s →
      (∀ x : K, s (algebraMap K _ x) = algebraMap K _ (σ x)) → s = CT.adMap σ := by
  intro K _ _ σ s hs h
  exact ext_of_field s _ hs (CT.continuous_adMap σ) fun x => (h x).trans (adMap_algebraMap σ x).symm
end UpperTheory.ConvolutionTheory.K
