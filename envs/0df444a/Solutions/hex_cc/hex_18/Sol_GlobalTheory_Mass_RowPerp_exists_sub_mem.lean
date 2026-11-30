-- Prove2me | solution 1 for GlobalTheory.Mass.RowPerp.exists_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:17:04.94804+00:00
-- url     : https://prove2.me/submissions/2ba75863-cd3b-490f-833a-dd4340184214

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Theorems.hex_e7.hex_35.Thm_GlobalTheory_Mass_RowPerp_exists_smul_mem
import Theorems.hex_4e.hex_ca.Thm_GlobalTheory_Mass_RowPerp_swap_mem
import Theorems.hex_83.hex_cf.Thm_GlobalTheory_Mass_RowPerp_mem_of_perp_perp
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_ec.hex_6d.Thm_Formalism_HermitianLatticesTheory_dualLattice_basis
import Theorems.hex_d7.hex_3f.Thm_Formalism_HermitianLatticesTheory_dualLattice_denom
import Theorems.hex_39.hex_0e.Thm_Formalism_HermitianLatticesTheory_dualLattice_dualBasis
import Theorems.hex_0b.hex_c2.Thm_Formalism_HermitianLatticesTheory_dualLattice_repr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowPerp
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.Mass.RowPerp
theorem _root_.solution {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hn : h.Nondegenerate)
    {Λ : Submodule (𝓞 K) V} (hΛ : Submodule.IsLattice K Λ) (hu : IsUnimodular h Λ) (U : Submodule K V) (v : V)
    (H : ∀ y ∈ Λ, (∀ u ∈ U, h u y = 0) → h v y ∈ (1 : Submodule (𝓞 K) K)) : ∃ l ∈ Λ, v - l ∈ U := by
  let P : Submodule K V := perp h U
  have hP : ∀ y, y ∈ P ↔ ∀ u ∈ U, h u y = 0 := fun y => by simp [P, perp, Submodule.mem_iInf]
  let φ : Λ →ₗ[𝓞 K] (V ⧸ P) := (P.mkQ.restrictScalars (𝓞 K)) ∘ₗ Λ.subtype
  have : Module.Finite (𝓞 K) Λ := Module.Finite.iff_fg.mpr hΛ.fg
  have : Module.IsTorsionFree (𝓞 K) (V ⧸ P) := Module.IsTorsionFree.trans_faithfulSMul (𝓞 K) K _
  have : Module.FinitePresentation (𝓞 K) (LinearMap.range φ) := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 K) (LinearMap.range φ) := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs'⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  let p : Λ →ₗ[𝓞 K] Λ := LinearMap.id - s ∘ₗ φ.rangeRestrict
  have hp : ∀ y : Λ, (p y : V) ∈ P := fun y => by
    have e : φ.rangeRestrict (p y) = 0 := by
      have := LinearMap.congr_fun hs' (φ.rangeRestrict y)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, this, sub_self]
    exact (Submodule.Quotient.mk_eq_zero P).1 (congrArg Subtype.val e)
  have hp1 : ∀ y : Λ, (y : V) ∈ P → p y = y := fun y hy => by
    have e : φ.rangeRestrict y = 0 := Subtype.ext ((Submodule.Quotient.mk_eq_zero P).2 hy)
    simp [p, e]
  let g : Λ →ₗ[𝓞 K] K := ((h v).restrictScalars (𝓞 K)) ∘ₗ Λ.subtype ∘ₗ p
  have hg : ∀ y, g y ∈ LinearMap.range (Algebra.linearMap (𝓞 K) K) := fun y =>
    Submodule.mem_one.1 (H _ (p y).2 ((hP _).1 (hp y)))
  let f := g.codRestrictOfInjective (Algebra.linearMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K) hg
  have hf : ∀ y, algebraMap (𝓞 K) K (f y) = h v (p y) := fun y =>
    g.codRestrictOfInjective_comp_apply _ _ hg y
  obtain ⟨t, _, b, hbv, hsL⟩ := dualLattice_basis (R := 𝓞 K) Λ hΛ.span_eq_top
  obtain ⟨bs, hbs⟩ := dualLattice_dualBasis h hn b
  obtain ⟨d, hd0, hdL⟩ := dualLattice_denom (R := 𝓞 K) b Λ hΛ.fg
  obtain ⟨w, hw⟩ := dualLattice_repr h hs b bs hbs Λ (fun i => by rw [hbv]; exact hsL i.2) d hd0 hdL f
  refine ⟨w, ?_, mem_of_perp_perp hn U _ fun y hy => ?_⟩
  · rw [← hu, dualBasic_mem_dual]
    exact fun y hy => swap_mem hs (Submodule.mem_one.2 ⟨_, (hw y hy).symm⟩)
  · obtain ⟨c, hc0, hc⟩ := exists_smul_mem hΛ y
    have h1 := hw _ hc
    rw [hf, hp1 _ (by
      change c • y ∈ P
      rw [← algebraMap_smul K c y]; exact P.smul_mem _ ((hP y).2 hy))] at h1
    change h w (c • y) = h v (c • y) at h1
    rw [← algebraMap_smul K c y, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    have := mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc0) h1
    rw [map_sub, LinearMap.sub_apply, this, sub_self]
end GlobalTheory.Mass.RowPerp
