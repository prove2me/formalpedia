-- Prove2me | solution 1 for GlobalTheory.Mass.RowMean.glue_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:20:46.23552+00:00
-- url     : https://prove2.me/submissions/873b3f35-877f-4942-abef-c079c22feb6d

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_f9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibres
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumTransportEquivariant
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProd
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmDataMaximalRealSubfield
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbSumFibreEquiv
import Theorems.hex_ab.hex_d9.Thm_GlobalTheory_Mass_RowMean_mem_glue
import Theorems.hex_1b.hex_30.Thm_GlobalTheory_Mass_RowMean_decomp
import Theorems.hex_ae.hex_89.Thm_GlobalTheory_Mass_RowMean_pair
import Theorems.hex_66.hex_96.Thm_GlobalTheory_Mass_RowMean_decomp_unique
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_96.hex_da.Thm_Formalism_HermitianLatticesTheory_genusBasic_hsmul_left
import Theorems.hex_3a.hex_20.Thm_Formalism_HermitianLatticesTheory_genusBasic_hsmul_right
import Theorems.hex_f6.hex_e5.Thm_Formalism_HermitianLatticesTheory_locBasic_sigma_spec
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedHermitianSpace_IsBalancedSpace_eq
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_Mass_StabSplit_res_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.Mass.StabSplit.res_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowMean
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.SplitOver
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) {T : ℕ} (hT : T.Prime) {z : V} {U : Submodule K V}
  (hz : h z z = -(T : K)) (hU : ∀ v, v ∈ U ↔ h z v = 0)
variable {M : Submodule (𝓞 K) U} (hM : IsIntLat (hRes h U) M) {x : U} (hx : x ∈ dual (hRes h U) M)
  (g1 : ∀ y ∈ dual (hRes h U) M, ∃ r : 𝓞 K, y - r • x ∈ M)
  (g2 : ∀ r : 𝓞 K, r • x ∈ M ↔ r ∈ Ideal.span {(T : 𝓞 K)})
  {c : 𝓞 K} (hc : algebraMap (𝓞 K) K c = T * hRes h U x x)
  (hc' : ∀ r : 𝓞 K, r * c ∈ Ideal.span {(T : 𝓞 K)} → r ∈ Ideal.span {(T : 𝓞 K)})
omit [FiniteDimensional K V]
include hs hT hz hU hM hx g1 g2 hc hc'
namespace GlobalTheory.Mass.RowMean
theorem _root_.solution (b : 𝓞 K) (hb : b * cj b - c ∈ Ideal.span {(T : 𝓞 K)}) :
    Submodule.IsLattice K (glue U M x z (algebraMap (𝓞 K) K b / T)) ∧
    IsUnimodular h (glue U M x z (algebraMap (𝓞 K) K b / T)) ∧
    (∀ t : K, t • z ∈ glue U M x z (algebraMap (𝓞 K) K b / T) ↔ t ∈ (1 : Submodule (𝓞 K) K)) ∧
    latIn U (glue U M x z (algebraMap (𝓞 K) K b / T)) = M := by
  have T0 : (T : K) ≠ 0 := Nat.cast_ne_zero.2 hT.ne_zero
  have hsU : (hRes h U).IsSymm := ⟨fun a b => hs.eq (a : V) (b : V)⟩
  have sp : ∀ r : 𝓞 K, star (algebraMap (𝓞 K) K r) = algebraMap (𝓞 K) K (cj r) := fun r =>
    (locBasic_sigma_spec genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range r).symm
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 hb
  have hbu : ∀ r : 𝓞 K, r * b ∈ Ideal.span {(T : 𝓞 K)} → r ∈ Ideal.span {(T : 𝓞 K)} := by
    intro r hr
    apply hc'
    have : r * c = r * b * cj b - r * (b * cj b - c) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_left _ _ hb)
  have hbu' : ∀ r : 𝓞 K, r * cj b ∈ Ideal.span {(T : 𝓞 K)} → r ∈ Ideal.span {(T : 𝓞 K)} := by
    intro r hr
    apply hc'
    have : r * c = r * cj b * b - r * (b * cj b - c) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_left _ _ hb)
  set L := glue U M x z (algebraMap (𝓞 K) K b / T) with hL
  have mem := mem_glue U M x z (algebraMap (𝓞 K) K b / T)
  rw [← hL] at mem
  have mM : ∀ m ∈ M, (m : V) ∈ L := fun m hm => (mem _).2 ⟨m, hm, 0, 0, by simp⟩
  have mz : z ∈ L := (mem _).2 ⟨0, M.zero_mem, 0, 1, by simp⟩
  have mv : (x : V) + (algebraMap (𝓞 K) K b / T) • z ∈ L := (mem _).2 ⟨0, M.zero_mem, 1, 0, by simp⟩
  have hxx : hRes h U x x = algebraMap (𝓞 K) K c / T := by rw [hc]; field_simp
  have hkk : algebraMap (𝓞 K) K c =
      algebraMap (𝓞 K) K b * algebraMap (𝓞 K) K (cj b) - algebraMap (𝓞 K) K k * T := by
    have := congrArg (algebraMap (𝓞 K) K) hk
    simp only [map_mul, map_sub, map_natCast] at this
    rw [this]; ring
  have hint : IsIntegralLat h L := by
    intro w hw w' hw'
    obtain ⟨m, hm, r, s, rfl⟩ := (mem w).1 hw
    obtain ⟨m', hm', r', s', rfl⟩ := (mem w').1 hw'
    obtain ⟨α, hα⟩ := Submodule.mem_one.1 (hM.2 m hm m' hm')
    obtain ⟨β, hβ⟩ := Submodule.mem_one.1 ((dualBasic_mem_dual _ M x).1 hx m hm)
    obtain ⟨γ, hγ⟩ := Submodule.mem_one.1 ((dualBasic_mem_dual _ M x).1 hx m' hm')
    have hγ' : hRes h U x m' = algebraMap (𝓞 K) K (cj γ) := by
      rw [← sp, hγ]; exact (hsU.eq _ _).symm
    rw [pair h hs hz hU]
    simp only [map_add, LinearMap.add_apply, genusBasic_hsmul_right,
      genusBasic_hsmul_left genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range]
    rw [← hα, ← hβ, hγ', hxx, hkk]
    refine Submodule.mem_one.2 ⟨α + r' * β + cj r * cj γ - cj r * r' * k - cj r * cj b * s' -
      cj s * r' * b - T * cj s * s', ?_⟩
    simp only [map_add, map_sub, map_mul, map_natCast, star_add, star_mul', star_div₀, star_natCast, sp]
    field_simp
    ring
  refine ⟨⟨?_, ?_⟩, ?_, fun t => ⟨fun ht => ?_, ?_⟩, ?_⟩
  · exact ((hM.1.fg.map _).sup (Submodule.fg_span_singleton _)).sup (Submodule.fg_span_singleton _)
  · rw [eq_top_iff]
    intro v _
    obtain ⟨u, t, rfl⟩ := decomp h hT hz hU v
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span mz))
    have hu : u ∈ Submodule.span K (M : Set U) := by rw [hM.1.span_eq_top]; trivial
    exact Submodule.span_mono (by rintro _ ⟨m, hm, rfl⟩; exact mM m hm)
      (Submodule.apply_mem_span_image_of_mem_span U.subtype hu)
  · refine ((dualBasic (𝓞 K) K V h hs star_algebraMap_ringOfIntegers_mem_range).2.2.2.2 L).2 ⟨hint, fun w hw => ?_⟩
    obtain ⟨u, t, rfl⟩ := decomp h hT hz hU w
    have hw' := (dualBasic_mem_dual h L _).1 hw
    have hu : u ∈ dual (hRes h U) M := by
      rw [dualBasic_mem_dual]
      intro m hm
      have := pair h hs hz hU m u 0 t
      simp only [zero_smul, add_zero, star_zero, mul_zero, zero_mul, sub_zero] at this
      rw [← this]
      exact hw' _ (mM m hm)
    obtain ⟨r, hr⟩ := g1 u hu
    obtain ⟨s, hs'⟩ := Submodule.mem_one.1 (hw' z mz)
    have e1 := pair h hs hz hU 0 u 1 t
    simp only [one_smul, Submodule.coe_zero, zero_add, star_one, mul_one, map_zero, LinearMap.zero_apply,
      zero_sub] at e1
    rw [e1] at hs'
    have w1 : ((u - r • x + r • x : U) : V) + (algebraMap (𝓞 K) K r * (algebraMap (𝓞 K) K b / T) +
      algebraMap (𝓞 K) K 0) • z ∈ L := (mem _).2 ⟨_, hr, r, 0, rfl⟩
    have w2 := Submodule.sub_mem _ (hw' _ mv) (hint _ mv _ w1)
    rw [pair h hs hz hU, pair h hs hz hU, sub_add_cancel] at w2
    obtain ⟨p, hp⟩ := Submodule.mem_one.1 w2
    have ht : t = -(algebraMap (𝓞 K) K s) / T := by rw [hs']; field_simp
    have : (s + r * b) * cj b ∈ Ideal.span {(T : 𝓞 K)} := by
      refine Ideal.mem_span_singleton'.2 ⟨p, genusCovol_hinj (K := K) ?_⟩
      simp only [map_add, map_mul, map_natCast]
      rw [hp, ht]
      simp only [star_div₀, star_natCast, sp, map_zero]
      field_simp
      ring
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (hbu' _ this)
    refine (mem _).2 ⟨_, hr, r, -q, ?_⟩
    rw [sub_add_cancel]
    congr 2
    have := congrArg (algebraMap (𝓞 K) K) hq
    simp only [map_add, map_mul, map_natCast] at this
    rw [ht, map_neg]
    field_simp
    linear_combination this
  · obtain ⟨m, hm, r, s, e⟩ := (mem _).1 ht
    have e' : ((0 : U) : V) + t • z = _ := (zero_add _).trans e
    obtain ⟨e1, rfl⟩ := decomp_unique h hT hz hU e'
    have : r • x ∈ M := by
      rw [← neg_eq_iff_add_eq_zero.2 e1.symm]
      exact M.neg_mem hm
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 ((g2 r).1 this)
    refine Submodule.mem_one.2 ⟨q * b + s, ?_⟩
    simp only [map_add, map_mul, map_natCast]
    field_simp
  · intro ht
    obtain ⟨s, rfl⟩ := Submodule.mem_one.1 ht
    rw [algebraMap_smul]
    exact L.smul_mem s mz
  · ext u
    refine ⟨fun hu => ?_, fun hu => mM u hu⟩
    obtain ⟨m, hm, r, s, e⟩ := (mem _).1 hu
    have e' : (u : V) + (0 : K) • z = _ := (by simp : (u : V) + (0 : K) • z = u).trans e
    obtain ⟨rfl, e2⟩ := decomp_unique h hT hz hU e'
    refine M.add_mem hm ((g2 r).2 (hbu r (Ideal.mem_span_singleton'.2 ⟨-s, genusCovol_hinj (K := K) ?_⟩)))
    simp only [map_neg, map_mul, map_natCast]
    field_simp at e2
    linear_combination e2
end GlobalTheory.Mass.RowMean
