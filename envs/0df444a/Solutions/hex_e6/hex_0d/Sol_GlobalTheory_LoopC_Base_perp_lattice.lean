-- Prove2me | solution 1 for GlobalTheory.LoopC.Base.perp_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:49:08.894133+00:00
-- url     : https://prove2.me/submissions/9888b3e6-b395-4023-8bc8-66cacfe4262f

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Theorems.hex_f5.hex_98.Thm_GlobalTheory_LoopC_Base_idxN_of_gen
import Theorems.hex_45.hex_16.Thm_GlobalTheory_LoopC_Base_exists_rep
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_2f.hex_82.Thm_Formalism_L2_Pj_FJ_exists_smul_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_63.hex_38.Thm_GlobalTheory_Mass_FiniteClasses_of_le
import Theorems.hex_c9.hex_cf.Thm_GlobalTheory_UnimodQuot_exists_rep
import Theorems.hex_96.hex_63.Thm_GlobalTheory_UnimodQuot_exists_smul_mem
import Theorems.hex_0f.hex_46.Thm_GlobalTheory_UnimodQuot_star_mem_one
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
import Theorems.hex_82.hex_1c.Thm_UpperTheory_Reformulated_B_LocalSituation_exists_smul_mem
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Base
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [FiniteDimensional K V]
variable {W : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] [FiniteDimensional K W]
set_option maxHeartbeats 1000000
namespace GlobalTheory.LoopC.Base
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (hn : h.Nondegenerate) {Λ : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K Λ) (hU : IsUnimodular h Λ)
    (hW : W →ₗ⋆[K] W →ₗ[K] K) (hsW : hW.IsSymm) (hnW : hW.Nondegenerate) (ι : W →ₗ[K] V)
    (hι : ∀ a b, h (ι a) (ι b) = hW a b) (X : Submodule K V) (z : V) (T : ℕ) (hT : T ≠ 0)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, h x y = 0) (hXz : ∀ x ∈ X, h x z = 0) (hXW : ∀ x ∈ X, ∀ w, h x (ι w) = 0)
    (hzW : ∀ w, h z (ι w) = 0) (hzz : h z z = -(T : K)) (hz : z ∈ Λ)
    (hdec : ∀ v, (∀ x ∈ X, h x v = 0) → h z v = 0 → ∃ w, ∃ x ∈ X, v = ι w + x)
    (hprim : ∀ c : K, ∀ x ∈ X, c • z + x ∈ Λ → ∃ o : 𝓞 K, (o : K) = c)
    (L : Submodule (𝓞 K) W) (hmem : ∀ w, w ∈ L ↔ ∃ x ∈ X, ι w + x ∈ Λ) :
    Submodule.IsLattice K L ∧ IsIntegralLat hW L ∧ idxN (dual hW L) L = T ^ Module.finrank ℚ K := by
  have hT0 : (T : K) ≠ 0 := by exact_mod_cast hT
  have sw : ∀ {x y : V}, h x y = 0 → h y x = 0 := fun {x y} e => by rw [← hs.eq, e, map_zero]
  have hint : ∀ x ∈ Λ, ∀ y ∈ Λ, h x y ∈ (1 : Submodule (𝓞 K) K) := fun x hx y hy =>
    (dualBasic_mem_dual _ _ _).1 (hU.symm ▸ hy : y ∈ dual h Λ) x hx
  have prod : ∀ (a b : W) (c : K), ∀ x ∈ X, ∀ y ∈ X, h (ι a + x) (ι b + c • z + y) = hW a b := by
    intro a b c x hx y hy
    simp [hι, hXX x hx y hy, hXz x hx, hXW x hx, sw (hXW y hy a), sw (hzW a)]
  have hI : IsIntegralLat hW L := by
    intro a ha b hb
    obtain ⟨x, hx, ha⟩ := (hmem a).1 ha
    obtain ⟨y, hy, hb⟩ := (hmem b).1 hb
    have := prod a b 0 x hx y hy
    rw [zero_smul, add_zero] at this
    exact this ▸ hint _ ha _ hb
  have hinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    refine (Submodule.mem_bot _).2 (hnW.2 x fun y => ?_)
    rw [← hι, LinearMap.mem_ker.1 hx, map_zero]
  have hL1 : Submodule.IsLattice K (Λ.comap (ι.restrictScalars (𝓞 K))) := by
    refine ⟨?_, ?_⟩
    · refine Submodule.fg_of_fg_map_injective (ι.restrictScalars (𝓞 K)) hinj ?_
      exact Submodule.FG.of_le hL.fg (Submodule.map_comap_le _ _)
    · rw [eq_top_iff]
      intro u _
      obtain ⟨s, hs⟩ := GlobalTheory.UnimodQuot.exists_smul_mem hL (ι u)
      have h0 : algebraMap (𝓞 K) K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
      refine (Submodule.smul_mem_iff _ h0).1 (Submodule.subset_span ?_)
      show ι (algebraMap (𝓞 K) K s • u) ∈ Λ
      rw [map_smul, algebraMap_smul]; exact hs
  have hle1 : Λ.comap (ι.restrictScalars (𝓞 K)) ≤ L := fun w hw =>
    (hmem w).2 ⟨0, X.zero_mem, by rw [add_zero]; exact hw⟩
  have hst : ∀ r : 𝓞 K, star (algebraMap (𝓞 K) K r) ∈ Set.range (algebraMap (𝓞 K) K) := fun r =>
    Submodule.mem_one.1 (GlobalTheory.UnimodQuot.star_mem_one (Submodule.mem_one.2 ⟨r, rfl⟩))
  have hLat : Submodule.IsLattice K L := by
    refine ⟨?_, ?_⟩
    · refine Submodule.FG.of_le (dualLattice (𝓞 K) K W hW hsW hnW hst _ hL1).1.fg fun w hw => ?_
      exact (dualBasic_mem_dual _ _ _).2 fun y hy => hI y (hle1 hy) w hw
    · rw [eq_top_iff, ← hL1.span_eq_top]
      exact Submodule.span_mono hle1
  refine ⟨hLat, hI, ?_⟩
  have dec : ∀ l, (∀ x ∈ X, h x l = 0) → ∃ w, ∃ x ∈ X, l = ι w + (-(h z l) * (T : K)⁻¹) • z + x := by
    intro l hl
    obtain ⟨w, x, hx, e⟩ := hdec (l + (h z l * (T : K)⁻¹) • z)
      (fun x hx => by simp [hl x hx, hXz x hx]) (by simp [hzz]; field_simp; ring)
    refine ⟨w, x, hx, ?_⟩
    rw [add_right_comm, ← e, neg_mul, neg_smul]; abel
  obtain ⟨l0, hl0, h0⟩ := exists_rep h hs hn hL hU (X ⊔ Submodule.span K {z}) ((-(T : K)⁻¹) • h z) (by
    intro y hy hy'
    obtain ⟨x, hx, y', hy2, rfl⟩ := Submodule.mem_sup.1 hy'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy2
    obtain ⟨o, ho⟩ := hprim c x hx (by rwa [add_comm])
    refine Submodule.mem_one.2 ⟨o, ?_⟩
    have : algebraMap (𝓞 K) K o = c := ho
    simp [this, hzz, sw (hXz x hx)]
    field_simp)
  have h01 : h z l0 = 1 := by
    rw [← hs.eq, h0 z (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))]
    simp [hzz, hT0]
  obtain ⟨w0, x0, hx0, e0⟩ := dec l0 fun x hx => sw (by
    rw [h0 x (Submodule.mem_sup_left hx)]; simp [sw (hXz x hx)])
  rw [h01] at e0
  rw [idxN_of_gen (w := w0) ?_ (Ideal.span {(T : 𝓞 K)}) ?_ ?_, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  · refine (dualBasic_mem_dual _ _ _).2 fun a ha => ?_
    obtain ⟨x, hx, ha⟩ := (hmem a).1 ha
    rw [← prod a w0 _ x hx x0 hx0, ← e0]
    exact hint _ ha _ hl0
  · intro a
    have e1 : ∀ x, ι (a • w0) + x = a • l0 + ((algebraMap (𝓞 K) K a * (T : K)⁻¹) • z +
        (x - algebraMap (𝓞 K) K a • x0)) := by
      intro x
      rw [e0, ← algebraMap_smul K a w0, ← algebraMap_smul K a, map_smul]
      module
    rw [hmem, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨x, hx, e⟩
      rw [e1, Λ.add_mem_iff_right (Λ.smul_mem a hl0)] at e
      obtain ⟨o, ho⟩ := hprim _ _ (X.sub_mem hx (X.smul_mem _ hx0)) e
      refine ⟨o, IsFractionRing.injective (𝓞 K) K ?_⟩
      have : algebraMap (𝓞 K) K o = _ := ho
      rw [map_mul, this, map_natCast]
      field_simp
    · rintro ⟨o, rfl⟩
      refine ⟨_, X.smul_mem (algebraMap (𝓞 K) K (o * T)) hx0, ?_⟩
      rw [e1, sub_self, add_zero, map_mul, map_natCast, mul_assoc, mul_inv_cancel₀ hT0, mul_one, algebraMap_smul]
      exact Λ.add_mem (Λ.smul_mem _ hl0) (Λ.smul_mem _ hz)
  · intro w hw
    obtain ⟨l, hl, h1⟩ := exists_rep h hs hn hL hU (LinearMap.range ι ⊔ X) (h (ι w)) (by
      intro y hy hy'
      obtain ⟨_, ⟨a, rfl⟩, x, hx, rfl⟩ := Submodule.mem_sup.1 hy'
      rw [map_add, sw (hXW x hx w), add_zero, hι, ← hsW.eq]
      exact GlobalTheory.UnimodQuot.star_mem_one ((dualBasic_mem_dual _ _ _).1 hw a ((hmem a).2 ⟨x, hx, hy⟩)))
    obtain ⟨w', x, hx, e⟩ := dec l fun x hx => sw (by
      rw [h1 x (Submodule.mem_sup_right hx), sw (hXW x hx w)])
    have hww : w' = w := by
      refine sub_eq_zero.1 (hnW.2 _ fun a => ?_)
      have a1 := h1 (ι a) (Submodule.mem_sup_left ⟨a, rfl⟩)
      have a2 := prod a w' (-(h z l) * (T : K)⁻¹) 0 X.zero_mem x hx
      rw [← e, add_zero, ← hs.eq, a1, hs.eq, hι] at a2
      rw [map_sub, a2, sub_self]
    subst hww
    obtain ⟨c, hc⟩ := Submodule.mem_one.1 (hint z hz l hl)
    refine ⟨c, (hmem _).2 ⟨x - algebraMap (𝓞 K) K c • x0, X.sub_mem hx (X.smul_mem _ hx0), ?_⟩⟩
    have : ι (w' - c • w0) + (x - algebraMap (𝓞 K) K c • x0) = l - c • l0 := by
      rw [← hc] at e
      rw [e, e0, ← algebraMap_smul K c w0, ← algebraMap_smul K c, map_sub, map_smul]
      module
    rw [this]
    exact Λ.sub_mem hl (Λ.smul_mem _ hl0)
end GlobalTheory.LoopC.Base
