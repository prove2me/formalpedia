-- Prove2me | solution 1 for GlobalTheory.DetGen.addVal_det_le_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:20.658286+00:00
-- url     : https://prove2.me/submissions/a474ad34-6bc3-4091-8946-0a7bdd554e7a

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLen
import Theorems.hex_ee.hex_72.Thm_P2M_GlobalTheory_DetGen_length_quot_le_of_ker_le__428fa5983b85
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ce.hex_79.Thm_GlobalTheory_length_quotient_range_mulVecLin_eq_addVal_det
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open IsDiscreteValuationRing
open GlobalTheory GlobalTheory.DetGen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.DetGen
theorem _root_.solution {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module O V]
    (M : Matrix ι ι O) (π : (ι → FractionRing O) →ₗ[O] V)
    (hπ : ∀ y, π y = 0 → ∀ i, ∃ a, algebraMap O (FractionRing O) a = y i) (S : Submodule O V)
    (hS : ∀ y, (∀ p, ∃ a, algebraMap O (FractionRing O) a =
      (M.map (algebraMap O (FractionRing O))).mulVec y p) → π y ∈ S) :
    addVal O M.det ≤ Module.length O S := by
  have hinj : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O _
  set M' := M.map (algebraMap O (FractionRing O)) with hM'
  by_cases h0 : M.det = 0
  · obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hh
      exact hv0 (funext hh)
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
    have key : ∀ n : ℕ, (n : ℕ∞) ≤ Module.length O S := by
      intro n
      let y : ι → FractionRing O := fun k =>
        (algebraMap O (FractionRing O) (v i * ϖ ^ n))⁻¹ * algebraMap O (FractionRing O) (v k)
      have hy : M'.mulVec y = 0 := by
        have : y = (algebraMap O (FractionRing O) (v i * ϖ ^ n))⁻¹ • (algebraMap O (FractionRing O) ∘ v) := rfl
        rw [this, Matrix.mulVec_smul]
        funext p
        have h1 := RingHom.map_mulVec (algebraMap O (FractionRing O)) M v p
        rw [hv] at h1
        simp only [Pi.smul_apply, hM', ← h1]
        simp
      have hyS : π y ∈ S := hS y fun p => ⟨0, by rw [hy]; simp⟩
      have h2 := length_quot_le_of_ker_le' (LinearMap.toSpanSingleton O S ⟨π y, hyS⟩)
        (Ideal.span {ϖ ^ n}) (by
          intro a ha
          have h3 : π (a • y) = 0 := by
            rw [map_smul]
            exact congrArg Subtype.val (LinearMap.mem_ker.1 ha)
          obtain ⟨b, hb⟩ := hπ _ h3 i
          refine Ideal.mem_span_singleton'.2 ⟨b, hinj ?_⟩
          have h4 : algebraMap O (FractionRing O) (v i) ≠ 0 := fun h => hi (hinj (by simpa using h))
          have h5 : algebraMap O (FractionRing O) ϖ ≠ 0 := fun h => hϖ.ne_zero (hinj (by simpa using h))
          rw [map_mul, hb]
          simp only [y, Pi.smul_apply, Algebra.smul_def, map_mul, map_pow]
          field_simp)
      have h6 : Module.length O (O ⧸ Ideal.span {ϖ ^ n}) = addVal O (ϖ ^ n) := Ring.ord_eq_addVal _
      rw [h6, addVal_pow, addVal_uniformizer hϖ] at h2
      simpa using h2
    have : Module.length O S = ⊤ := by
      by_contra hne
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
      have := key (k + 1)
      rw [← hk] at this
      exact absurd (ENat.coe_le_coe.1 this) (by omega)
    rw [this]; exact le_top
  · have hdet : IsUnit M'.det := by
      have : M'.det = algebraMap O (FractionRing O) M.det := (RingHom.map_det _ M).symm
      rw [this]
      exact Ne.isUnit fun h => h0 (hinj (by simpa using h))
    let φ : (ι → O) →ₗ[O] (ι → FractionRing O) :=
      ((M'⁻¹).mulVecLin.restrictScalars O).comp (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) ι)
    have hφ : ∀ u, M'.mulVec (φ u) = algebraMap O (FractionRing O) ∘ u := by
      intro u
      change M'.mulVec ((M'⁻¹).mulVec (algebraMap O (FractionRing O) ∘ u)) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hφS : ∀ u, (π.comp φ) u ∈ S := fun u => hS (φ u) fun p => ⟨u p, by rw [hφ]; rfl⟩
    rw [← GlobalTheory.length_quotient_range_mulVecLin_eq_addVal_det]
    refine length_quot_le_of_ker_le' (LinearMap.codRestrict S (π.comp φ) hφS) _ ?_
    intro u hu
    have h3 : π (φ u) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hu)
    choose w hw using hπ _ h3
    refine ⟨w, funext fun p => hinj ?_⟩
    have h4 : φ u = algebraMap O (FractionRing O) ∘ w := funext fun i => (hw i).symm
    have h5 := congrFun (hφ u) p
    rw [h4] at h5
    rw [Matrix.mulVecLin_apply, RingHom.map_mulVec]
    exact h5
end GlobalTheory.DetGen
