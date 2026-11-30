-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.KInv.lint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:34:33.860319+00:00
-- url     : https://prove2.me/submissions/820f965f-1f21-45e8-a150-dd47c800ea0f

import Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
import Definitions.hex_de.hex_0a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_Lint
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_75.hex_a1.Thm_PositivityTheory_ThKCT_Unf_haar_eq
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
noncomputable section
open MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.KInv
open PositivityTheory.ThKCT.Unf
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Type} [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  {μN : Measure N} [SigmaFinite μN] [IsFiniteMeasureOnCompacts μN] {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0}
  (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
  (μT : Measure T) [μT.IsHaarMeasure]
include ν μH μT
namespace PositivityTheory.ThKG.Loc.KInv
theorem _root_.solution (h : Par μN nn ι mm χ) (hR : ∀ p, ∃ R : N → N, MeasurePreserving R μN μN ∧ ∀ x, nn x * nn p = nn (R x))
    {K : Subgroup G} (hK : IsCompact (K : Set G)) (μK : Measure K) [μK.IsHaarMeasure]
    (hG : ∀ g, ∃ p u t, ∃ k ∈ K, g = nn p * ι u * mm t * k) {f : G → ℝ≥0∞} (hf : Measurable f)
    (hP : ∀ p u t x, f (nn p * ι u * mm t * x) * χ t = f x) (g : G) : ∫⁻ k, f (k.1 * g) ∂μK = ∫⁻ k, f k.1 ∂μK := by
  obtain ⟨c, c0, ct, hc⟩ := haar_eq ν μH μT h hK μK hG
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : G)
  have hCK := hC.mul hK
  have cn := h.cn.measurable
  have ci := h.ci.measurable
  have cm := h.cm.measurable
  set b : G → ℝ≥0∞ := (C * (K : Set G)).indicator 1 with hb
  have mb : Measurable b := measurable_one.indicator hCK.measurableSet
  have bK : ∀ x, ∀ k ∈ K, b (x * k) = b x := fun x k hk => by
    have : x * k ∈ C * (K : Set G) ↔ x ∈ C * (K : Set G) :=
      ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨y, hy, z * k⁻¹, mul_mem hz (inv_mem hk), by
          change y * z = _ at e
          change y * (z * k⁻¹) = _
          rw [← mul_assoc, e, mul_inv_cancel_right]⟩,
        fun ⟨y, hy, z, hz, e⟩ => ⟨y, hy, z * k, mul_mem hz hk, by rw [← e]; exact (mul_assoc _ _ _).symm⟩⟩
    by_cases hx : x ∈ C * (K : Set G)
    · rw [hb, indicator_of_mem hx, indicator_of_mem (this.2 hx)]; rfl
    · rw [hb, indicator_of_notMem hx, indicator_of_notMem (mt this.1 hx)]
  set B : G → ℝ≥0∞ := fun y => ∫⁻ t, ∫⁻ u, ∫⁻ p, b (nn p * ι u * mm t * y) ∂μN ∂μH ∂μT with hB
  have B1 : ∀ y, B y = B 1 := fun y => by
    obtain ⟨p', u', t', k, hk, rfl⟩ := hG y
    have e1 : ∀ t u, ∫⁻ p, b (nn p * ι u * mm t * (nn p' * ι u' * mm t' * k)) ∂μN =
        ∫⁻ p, b (nn p * ι (u * u') * mm (t * t') * 1) ∂μN := fun t u => by
      obtain ⟨L₃, -, -, h3⟩ := h.h3 t
      obtain ⟨L₂, -, h2⟩ := h.h2 u
      obtain ⟨R, hRm, hR'⟩ := hR (L₂ (L₃ p'))
      rw [← hRm.lintegral_comp (f := fun p => b (nn p * ι (u * u') * mm (t * t') * 1)) (by fun_prop)]
      refine lintegral_congr fun p => ?_
      rw [← hR', ← bK (nn p * nn (L₂ (L₃ p')) * ι (u * u') * mm (t * t') * 1) k hk]
      congr 1
      calc nn p * ι u * mm t * (nn p' * ι u' * mm t' * k) = nn p * (ι u * (mm t * nn p')) * (ι u' * mm t' * k) := by group
        _ = nn p * nn (L₂ (L₃ p')) * ι u * (mm t * ι u') * mm t' * k := by
          rw [h3, ← mul_assoc (ι u), h2]; group
        _ = _ := by rw [h.h4, map_mul, map_mul]; group
    simp only [hB, e1]
    rw [← lintegral_mul_right_eq_self (fun t => ∫⁻ u, ∫⁻ p, b (nn p * ι u * mm t * 1) ∂μN ∂μH) t']
    exact lintegral_congr fun t => lintegral_mul_right_eq_self (fun u => ∫⁻ p, b (nn p * ι u * mm (t * t') * 1) ∂μN) u'
  have key : ∀ (f' : G → ℝ≥0∞), Measurable f' → (∀ p u t x, f' (nn p * ι u * mm t * x) * χ t = f' x) → ∀ y,
      c * ∫⁻ x, f' x * b (x * y) ∂ν = (∫⁻ k, f' k.1 ∂μK) * B 1 := fun f' hf' hP' y => by
    rw [hc _ (by fun_prop), ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun k => ?_
    rw [← B1 (k.1 * y), hB, ← lintegral_const_mul _ (by
      refine Measurable.lintegral_prod_right' (f := fun z : T × H => ∫⁻ p, b (nn p * ι z.2 * mm z.1 * (k.1 * y)) ∂μN) ?_
      exact Measurable.lintegral_prod_right' (f := fun z : (T × H) × N => b (nn z.2 * ι z.1.2 * mm z.1.1 * (k.1 * y)))
        (by fun_prop))]
    refine lintegral_congr fun t => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top, ← lintegral_const_mul _ (
      Measurable.lintegral_prod_right' (f := fun z : H × N => b (nn z.2 * ι z.1 * mm t * (k.1 * y))) (by fun_prop))]
    refine lintegral_congr fun u => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun p => ?_
    rw [← hP' p u t k.1, mul_assoc _ k.1 y]
    ring
  have Bt : B 1 ≠ ⊤ := by
    have hc' := h.emb.isCompact_preimage hCK
    have hc2 : IsCompact ((fun z : N × H × T => z.1) '' _) := hc'.image continuous_fst
    have hc3 : IsCompact ((fun z : N × H × T => z.2.1) '' _) := hc'.image (by fun_prop)
    have hc4 : IsCompact ((fun z : N × H × T => z.2.2) '' _) := hc'.image (by fun_prop)
    generalize hA : (fun z : N × H × T => z.1) '' _ = A at hc2
    generalize hD : (fun z : N × H × T => z.2.1) '' _ = D at hc3
    generalize hE : (fun z : N × H × T => z.2.2) '' _ = E at hc4
    have le : ∀ t u p, b (nn p * ι u * mm t * 1) ≤ E.indicator 1 t * (D.indicator 1 u * A.indicator 1 p) := fun t u p => by
      rw [mul_one]
      by_cases hm : nn p * ι u * mm t ∈ C * (K : Set G)
      · rw [hb, indicator_of_mem hm, indicator_of_mem (hE ▸ ⟨(p, u, t), hm, rfl⟩), indicator_of_mem (hD ▸ ⟨(p, u, t), hm, rfl⟩),
          indicator_of_mem (hA ▸ ⟨(p, u, t), hm, rfl⟩)]
        simp
      · rw [hb, indicator_of_notMem hm]; exact zero_le
    have i1 : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (S : Set X), ∫⁻ x, S.indicator 1 x ∂μ ≤ μ S := fun μ S =>
      (lintegral_indicator_le _ _).trans (by simp)
    have fin : ∀ {X : Type} (S : Set X) (x : X), S.indicator (1 : X → ℝ≥0∞) x ≠ ⊤ := fun S x =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_le_self' (fun _ _ => zero_le) x)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc4.measure_lt_top.ne (ENNReal.mul_ne_top hc3.measure_lt_top.ne
      hc2.measure_lt_top.ne) : μT E * (μH D * μN A) ≠ ⊤) ?_
    refine (lintegral_mono fun t => (?_ : _ ≤ E.indicator 1 t * (μH D * μN A))).trans ?_
    · refine (lintegral_mono fun u => (?_ : _ ≤ E.indicator 1 t * (D.indicator 1 u * μN A))).trans ?_
      · refine (lintegral_mono (le t u)).trans ?_
        rw [lintegral_const_mul' _ _ (fin _ _), lintegral_const_mul' _ _ (fin _ _)]
        gcongr
        exact i1 _ _
      · rw [lintegral_const_mul' _ _ (fin _ _), lintegral_mul_const' _ _ hc2.measure_lt_top.ne]
        gcongr
        exact i1 _ _
    · rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top hc3.measure_lt_top.ne hc2.measure_lt_top.ne)]
      gcongr
      exact i1 _ _
  have B0 : B 1 ≠ 0 := fun h0 => by
    have e := hc b mb
    have z : ∀ k : K, ∫⁻ t, (∫⁻ u, ∫⁻ p, b (nn p * ι u * mm t * k.1) ∂μN ∂μH) * χ t ∂μT = 0 := fun k => by
      have m : Measurable fun t => ∫⁻ u, ∫⁻ p, b (nn p * ι u * mm t * k.1) ∂μN ∂μH := by
        refine Measurable.lintegral_prod_right' (f := fun z : T × H => ∫⁻ p, b (nn p * ι z.2 * mm z.1 * k.1) ∂μN) ?_
        exact Measurable.lintegral_prod_right' (f := fun z : (T × H) × N => b (nn z.2 * ι z.1.2 * mm z.1.1 * k.1)) (by fun_prop)
      have := (lintegral_eq_zero_iff m).1 ((B1 k.1).trans h0)
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [this] with t ht
      rw [ht]; simp
    simp only [z, lintegral_zero, mul_eq_zero, c0, false_or] at e
    rw [hb, lintegral_indicator_one hCK.measurableSet] at e
    exact (Measure.measure_pos_of_mem_nhds ν (Filter.mem_of_superset hC1 fun x hx => (⟨x, hx, 1, one_mem K, mul_one x⟩ : x ∈ C * (K : Set G)))).ne' e
  have e1 := key (fun x => f (x * g)) (by fun_prop) (fun p u t x => by rw [mul_assoc _ x g, hP]) 1
  have e2 := key f hf hP g⁻¹
  rw [← lintegral_mul_right_eq_self _ g] at e2
  simp only [mul_inv_cancel_right, mul_one] at e1 e2
  exact (ENNReal.mul_left_inj B0 Bt).1 (e1.symm.trans e2)
end PositivityTheory.ThKG.Loc.KInv
