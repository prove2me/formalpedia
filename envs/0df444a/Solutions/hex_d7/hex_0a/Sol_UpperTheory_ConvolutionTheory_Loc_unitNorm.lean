-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.unitNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:19.599285+00:00
-- url     : https://prove2.me/submissions/29850995-28e7-4f96-89b2-bce825573268

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_9a.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_UnitNorm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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


section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
private theorem finiteField_norm_trace_surjective {k : Type} [Field k] [Finite k] (τ : k ≃+* k) (q : ℕ) (hq : orderOf τ = q) :
    (∀ u : k, τ u = u → ∃ w : k, ∏ i ∈ Finset.range q, (τ ^ i) w = u) ∧
      ∃ a : k, ∑ i ∈ Finset.range q, (τ ^ i) a = 1 := by
  classical
  subst hq
  haveI : Finite (k ≃+* k) := Finite.of_injective (fun f : k ≃+* k => (f : k → k)) DFunLike.coe_injective
  have hfin : IsOfFinOrder τ := isOfFinOrder_of_finite τ
  let G := Subgroup.zpowers τ
  let F := FixedPoints.subfield G k
  let e : Fin (orderOf τ) ≃ (k ≃ₐ[F] k) :=
    (finEquivZPowers hfin).trans (FixedPoints.toAlgAutMulEquiv G k).toEquiv
  have he : ∀ (i : Fin (orderOf τ)) (x : k), e i x = (τ ^ (i : ℕ)) x := fun i x => rfl
  constructor
  · intro u hu
    have hu' : u ∈ F := by
      rintro ⟨g, hg⟩
      have : Subgroup.zpowers τ ≤ MulAction.stabilizer (k ≃+* k) u := by
        rw [Subgroup.zpowers_le]; exact hu
      exact this hg
    obtain ⟨w, hw⟩ := FiniteField.norm_surjective F k ⟨u, hu'⟩
    refine ⟨w, ?_⟩
    have h := Algebra.norm_eq_prod_automorphisms F w
    rw [hw, ← e.prod_comp] at h
    rw [Finset.prod_range]
    exact h.symm
  · obtain ⟨w, hw⟩ := Algebra.trace_surjective F k 1
    refine ⟨w, ?_⟩
    have h := trace_eq_sum_automorphisms (K := F) w
    rw [hw, ← e.sum_comp, map_one] at h
    rw [Finset.sum_range]
    exact h.symm
private theorem unramified_norm_trace_surjective {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃+* E) (q : ℕ) (h : Unram σ q) :
    (∀ u : E, valuation E u = 1 → σ u = u →
      ∃ w : E, valuation E w ≤ 1 ∧ valuation E (∏ i ∈ Finset.range q, σ^[i] w - u) < 1) ∧
      ∃ a : E, valuation E a ≤ 1 ∧ valuation E (∑ i ∈ Finset.range q, σ^[i] a - 1) < 1 := by
  let s : 𝒪[E] ≃+* 𝒪[E] := σ.restrict 𝒪[E] 𝒪[E] fun x => by
    simp only [Valuation.mem_integer_iff, h.isom x]
  have hs : ∀ x : 𝒪[E], ((s x : 𝒪[E]) : E) = σ x := fun x => rfl
  have hsi : ∀ (i : ℕ) (x : 𝒪[E]), ((s^[i] x : 𝒪[E]) : E) = σ^[i] x := by
    intro i x
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hs, ih]
  let τ : 𝓀[E] ≃+* 𝓀[E] := IsLocalRing.ResidueField.mapEquiv s
  have hτ : ∀ x : 𝒪[E], τ (IsLocalRing.residue _ x) = IsLocalRing.residue _ (s x) := fun x => rfl
  have hτi : ∀ (i : ℕ) (x : 𝒪[E]), (τ ^ i) (IsLocalRing.residue _ x) = IsLocalRing.residue _ (s^[i] x) := by
    intro i x
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', pow_succ', RingAut.mul_apply, ih, hτ]
  have key : ∀ x y : 𝒪[E], IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ valuation E ((x : E) - y) < 1 := by
    intro x y
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    rfl
  have hord : orderOf τ = q := by
    rw [orderOf_eq_iff h.pos]
    constructor
    · ext z
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
      rw [hτi]
      exact congrArg (IsLocalRing.residue 𝒪[E]) (Subtype.ext ((hsi q x).trans (h.ord x)))
    · intro m hm hm0 he
      obtain ⟨x, hx, hx'⟩ := h.res m hm0 hm
      have := hτi m ⟨x, hx⟩
      rw [he, RingAut.one_apply, eq_comm, key, hsi] at this
      exact this.ne hx'
  obtain ⟨h1, z, hz⟩ := finiteField_norm_trace_surjective τ q hord
  constructor
  · intro u hu hσ
    obtain ⟨z, hz⟩ := h1 (IsLocalRing.residue _ (⟨u, hu.le⟩ : 𝒪[E])) (by
      rw [hτ]; congr 1; exact Subtype.ext hσ)
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    refine ⟨x, x.2, ?_⟩
    simp only [hτi] at hz
    rw [← map_prod, key] at hz
    simpa only [SubmonoidClass.coe_finsetProd, hsi] using hz
  · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    refine ⟨x, x.2, ?_⟩
    simp only [hτi] at hz
    rw [← map_sum, ← map_one (IsLocalRing.residue 𝒪[E]), key] at hz
    simpa only [AddSubmonoidClass.coe_finsetSum, hsi, OneMemClass.coe_one] using hz
private theorem prod_expand {E : Type} [Field E] [ValuativeRel E] (d : E) (hd : valuation E d ≤ 1) (x : ℕ → E)
    (hx : ∀ i, valuation E (x i) ≤ 1) (m : ℕ) :
    ∃ c : E, valuation E c ≤ 1 ∧
      ∏ i ∈ Finset.range m, (1 + d * x i) = 1 + d * ∑ i ∈ Finset.range m, x i + d ^ 2 * c := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, he⟩ := ih
    refine ⟨c + (∑ i ∈ Finset.range m, x i) * x m + d * c * x m, ?_, ?_⟩
    · have hS : valuation E (∑ i ∈ Finset.range m, x i) ≤ 1 := Valuation.map_sum_le _ fun i _ => hx i
      refine Valuation.map_add_le _ (Valuation.map_add_le _ hc ?_) ?_
      · rw [map_mul]; exact mul_le_one' hS (hx m)
      · rw [map_mul, map_mul]; exact mul_le_one' (mul_le_one' hd hc) (hx m)
    · rw [Finset.prod_range_succ, Finset.sum_range_succ, he]; ring
end

set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
open scoped WithZeroTopology
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (σ : E ≃+* E) (q : ℕ), Unram σ q →
      ∀ u : E, valuation E u = 1 → σ u = u → ∃ w : E, valuation E w = 1 ∧ ∏ i ∈ Finset.range q, σ^[i] w = u := by
  intro E _ _ _ _ σ q h u hu hσu
  obtain ⟨hres, a, ha, hTa⟩ := unramified_norm_trace_surjective σ q h
  obtain ⟨w₀, hw₀, hNw₀⟩ := hres u hu hσu
  have hit : ∀ (i : ℕ) (x : E), σ^[i] x = (σ ^ i) x := by
    intro i x
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', pow_succ', RingAut.mul_apply, ih]
  have hiso : ∀ (i : ℕ) (x : E), valuation E (σ^[i] x) = valuation E x := by
    intro i x
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', h.isom, ih]
  have hfix : ∀ (i : ℕ) (x : E), σ x = x → σ^[i] x = x := fun i x hx => Function.iterate_fixed hx i

  have hNfix : ∀ x : E, x ≠ 0 → σ (∏ i ∈ Finset.range q, σ^[i] x) = ∏ i ∈ Finset.range q, σ^[i] x := by
    intro x hx
    have e1 := Finset.prod_range_succ (fun i => σ^[i] x) q
    rw [Finset.prod_range_succ', h.ord] at e1
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at e1
    rw [map_prod]
    exact mul_right_cancel₀ hx e1
  have hTfix : ∀ x : E, σ (∑ i ∈ Finset.range q, σ^[i] x) = ∑ i ∈ Finset.range q, σ^[i] x := by
    intro x
    have e1 := Finset.sum_range_succ (fun i => σ^[i] x) q
    rw [Finset.sum_range_succ', h.ord] at e1
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at e1
    rw [map_sum]
    exact add_right_cancel e1
  have near : ∀ x y : E, valuation E y = 1 → valuation E (x - y) < 1 → valuation E x = 1 := by
    intro x y hy hxy
    rw [← hy] at hxy ⊢
    exact Valuation.map_eq_of_sub_lt _ hxy
  have hNv : ∀ x : E, valuation E (∏ i ∈ Finset.range q, σ^[i] x) = valuation E x ^ q := by
    intro x
    rw [map_prod]
    simp only [hiso, Finset.prod_const, Finset.card_range]

  obtain ⟨b, hb, hTb⟩ : ∃ b : E, valuation E b ≤ 1 ∧ ∑ i ∈ Finset.range q, σ^[i] b = 1 := by
    have hT1 := near _ _ (map_one _) hTa
    set T := ∑ i ∈ Finset.range q, σ^[i] a with hT
    have hT0 : T ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hT1
      exact zero_ne_one hT1
    refine ⟨a / T, by rw [map_div₀, hT1, div_one]; exact ha, ?_⟩
    have : ∀ i : ℕ, σ^[i] (a / T) = σ^[i] a / T := by
      intro i
      rw [hit, map_div₀, ← hit, ← hit, hfix i T (hTfix a)]
    simp only [this]
    rw [← Finset.sum_div, ← hT, div_self hT0]

  have hcσ : Continuous σ := by
    refine continuous_of_continuousAt_zero σ.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    refine ((IsValuativeTopology.hasBasis_nhds_zero E).tendsto_iff (IsValuativeTopology.hasBasis_nhds_zero E)).2 ?_
    intro γ _
    exact ⟨γ, trivial, fun x hx => (h.isom x).trans_lt hx⟩
  have hcont : Continuous fun x : E => valuation E (∏ i ∈ Finset.range q, σ^[i] x - u) :=
    IsValuativeTopology.continuous_valuation.comp
      ((continuous_finsetProd _ fun i _ => hcσ.iterate i).sub continuous_const)
  obtain ⟨w, hw, hmin⟩ := (IsNonarchimedeanLocalField.isCompact_closedBall E 1).exists_isMinOn ⟨w₀, hw₀⟩ hcont.continuousOn
  have hlt : valuation E (∏ i ∈ Finset.range q, σ^[i] w - u) < 1 := lt_of_le_of_lt (hmin hw₀) hNw₀
  have hN1 := near _ _ hu hlt
  have hw1 : valuation E w = 1 := by
    rw [hNv] at hN1
    exact (pow_eq_one_iff_of_nonneg zero_le h.pos.ne').1 hN1
  refine ⟨w, hw1, ?_⟩
  by_contra hne
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hw1
    exact zero_ne_one hw1
  have hNσ := hNfix w hw0
  set N := ∏ i ∈ Finset.range q, σ^[i] w with hN
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hN1
    exact zero_ne_one hN1
  set d := (u - N) / N with hd
  have hdσ : σ d = d := by rw [hd, map_div₀, map_sub, hσu, hNσ]
  have hdv : valuation E d = valuation E (N - u) := by
    rw [hd, map_div₀, hN1, div_one, Valuation.map_sub_swap]
  have hd1 : valuation E d < 1 := hdv ▸ hlt
  have hd0 : 0 < valuation E d := by
    rw [hdv, zero_lt_iff, Valuation.ne_zero_iff]
    exact sub_ne_zero.2 hne
  obtain ⟨c, hc, he⟩ := prod_expand d hd1.le (fun i => σ^[i] b) (fun i => (hiso i b).trans_le hb) q
  have hw' : valuation E (w * (1 + d * b)) ≤ 1 := by
    rw [map_mul, hw1, one_mul]
    refine Valuation.map_add_le _ (map_one _).le ?_
    rw [map_mul]; exact mul_le_one' hd1.le hb
  have hle : valuation E (N - u) ≤ valuation E (∏ i ∈ Finset.range q, σ^[i] (w * (1 + d * b)) - u) := hmin hw'
  have e1 : ∀ i : ℕ, σ^[i] (w * (1 + d * b)) = σ^[i] w * (1 + d * σ^[i] b) := by
    intro i
    rw [hit, map_mul, map_add, map_one, map_mul, ← hit, ← hit, ← hit, hfix i d hdσ]
  simp only [e1] at hle
  rw [Finset.prod_mul_distrib, he, hTb, ← hN, ← hdv] at hle
  have e2 : N * (1 + d * 1 + d ^ 2 * c) - u = N * (d * (d * c)) := by
    have : u = N * (1 + d) := by rw [hd]; field_simp; ring
    rw [this]; ring
  rw [e2, map_mul, hN1, one_mul, map_mul, map_mul] at hle
  have : valuation E d * (valuation E d * valuation E c) < valuation E d :=
    mul_lt_of_lt_one_right hd0 (lt_of_le_of_lt (mul_le_of_le_one_right' hc) hd1)
  exact absurd hle this.not_ge
end UpperTheory.ConvolutionTheory.Loc
