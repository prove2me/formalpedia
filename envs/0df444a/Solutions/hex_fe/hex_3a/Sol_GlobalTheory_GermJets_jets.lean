-- Prove2me | solution 1 for GlobalTheory.GermJets.jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:46:12.102816+00:00
-- url     : https://prove2.me/submissions/eed1ab8b-938a-4c60-b785-25071dc90ab5

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_09.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFie
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
import Theorems.hex_cd.hex_11.Thm_GlobalTheory_GermJets_exists_gen_of_top
import Theorems.hex_33.hex_60.Thm_GlobalTheory_GermJets_exists_unit_fnVal
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_GermJets_exists_comb
import Theorems.hex_c8.hex_81.Thm_GlobalTheory_GermJets_secLin_comb
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_GermJets_nuGe_sum
import Theorems.hex_72.hex_10.Thm_GlobalTheory_GermJets_nuGe_of_class
import Theorems.hex_6f.hex_cb.Thm_GlobalTheory_GermJets_exists_jet_map
import Theorems.hex_c6.hex_c3.Thm_GlobalTheory_GermJets_top_le_jet
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_da.hex_42.Thm_GlobalTheory_GermExist_isUnit_of_isSer1
import Theorems.hex_f4.hex_8f.Thm_GlobalTheory_GermExist_top_le_preimage_wchart
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_24.hex_83.Thm_GlobalTheory_JetSer_toJetHom_apply
import Theorems.hex_c1.hex_3d.Thm_GlobalTheory_NotLeSqSup_main
import Theorems.hex_76.hex_ee.Thm_GlobalTheory_SmallJets_small_characters_span_jets
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_3c.hex_ee.Thm_P2M_GlobalTheory_GermExist_unit_comp_prim__a51190ddb949
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermJets
namespace GlobalTheory.GermJets
theorem _root_.solution : Laws → Laws4 → TwistBCSpanStatement → JetSer.JetAlgSt → JetSer.RepSt → JetSer.SerSt →
    JetSer.SerExSt → FamGerm.GermExSt → JetsSt := by
  intro hL _ hT _ hrep hser hex _ E _ _ _ H V _ _ _ F _ _ _ _ _ _ y
  let _ := H.starRing
  intro rk b Cc M₀ hR q n hq hn
  have hLB := y.P.U.LG.isLB
  have hxj := top_le_jet y.hx n _ y.hj
  obtain ⟨τ, hτ⟩ := exists_gen_of_top
    (LB.LinComb y.P.U.LG.L (K := Fin 1) (fun _ => (y.x n).left ≫ 𝟙 y.t.G.left) (fun _ => (q : ℤ)))
    (linComb_isLB _ hLB _ _) (fun _ => y.j)
    (fun z hz => Set.mem_iInter.2 fun _ => by rw [Category.comp_id]; exact hxj hz)
  obtain ⟨l, σ, f, χ, a, hexp, hΦ, hχ, hsupp, hval, hspan⟩ :=
    SmallJets.small_characters_span_jets hL hT V y.ϖ y.hϖ y.P.D y.P.A y.t.G y.P.U y.Q y.hQ rk b Cc M₀ hR.1 hR.2.1
      hR.2.2.1 hR.2.2.2 q n hq hn y.d y.x y.hx τ hτ
  obtain ⟨u, hu, hua⟩ := exists_unit_fnVal y.P.U.LG.L hLB y.j (y.x n).left hxj q τ
  obtain ⟨ψ, hψ, hψS⟩ := exists_jet_map hrep y.hx n
  obtain ⟨h1, -⟩ := hex V y.t.G y.d y.x y.hx
  have hw : η[y.t.G] ≫ y.t.act.act H.w0 = η[y.t.G] := by
    have := y.t.act.hom H.w0
    exact IsMonHom.one_hom _
  obtain ⟨r, hr, -⟩ := h1 (LB.wchart y.P.U.LG.L (JetSer.primφ (y.t.act.act H.w0)) (fun _ => y.j))
    (GermExist.top_le_preimage_wchart _ _ y.j _ (fun k => by rw [GermExist.unit_comp_primφ _ hw k]; exact y.hj))
    (y.ρ.s (fun _ => y.j)).val
  have hS := fun i => (h1 (LB.wchart y.P.U.LG.L (K := Fin 1) (fun _ => 𝟙 y.t.G.left) (fun _ => y.j))
    (GermExist.top_le_preimage_wchart _ _ y.j _ (fun _ => by rw [Category.comp_id]; exact y.hj))
    ((σ i).f (fun _ => y.j))).exists
  choose S hS using hS
  obtain ⟨w, hw'⟩ := (GermExist.isUnit_of_isSer1 hrep hser y.hx (Units.isUnit _) hr).pow q
  have hSa : ∀ i, JetSer.toJet n (S i) = ψ (a i * u) := fun i =>
    (hψS _ (GermExist.top_le_preimage_wchart _ _ y.j _ (fun _ => by rw [Category.comp_id]; exact hxj)) _ _
      (hS i)).trans (congrArg ψ (hua (σ i) (a i) (hval i)))
  have hsp : Submodule.span V (Set.range fun i => JetSer.toJet n (S i * (w⁻¹).val)) = ⊤ := by
    rw [eq_top_iff]
    rintro t -
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨t', ht'⟩ := hψ (t * JetSer.toJetHom V _ n w.val)
    have hm : t' * (u'⁻¹).val ∈ Submodule.span V (Set.range a) := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun V).1 hm
    refine (Submodule.mem_span_range_iff_exists_fun V).2 ⟨c, ?_⟩
    have e1 : ∀ i, JetSer.toJet n (S i * (w⁻¹).val) = ψ (a i) * (ψ u'.val * JetSer.toJetHom V _ n (w⁻¹).val) := fun i => by
      rw [← JetSer.toJetHom_apply, map_mul, JetSer.toJetHom_apply n (S i), hSa, map_mul, _root_.mul_assoc]
    simp only [e1, ← smul_mul_assoc, ← map_smul]
    rw [← Finset.sum_mul, ← map_sum, hc, ← _root_.mul_assoc, ← map_mul, Units.inv_mul_cancel_right, ht',
      _root_.mul_assoc, ← map_mul, Units.mul_inv, map_one, _root_.mul_one]
  have hθ := fun i => (hΦ i).elim fun Φ hΦ' =>
    FamBaseChange.main hL.globalFns V (maximalIdeal V) y.P.D q Φ (f i) hΦ' F
  choose θ hθ using hθ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨gm, h0, hle, hge⟩ : ∃ gm : ℚ, 0 ≤ gm ∧ (gm : ℝ) ≤ (n : ℝ) ^ 2 * Cc / q ∧
      ∀ i, (y.Q (χ i) : ℚ) / q ≤ gm := by
    refine ⟨(⌊(n : ℝ) ^ 2 * Cc⌋ : ℤ) / q, ?_, ?_, fun i => ?_⟩
    · have : 0 ≤ ⌊(n : ℝ) ^ 2 * Cc⌋ := Int.floor_nonneg.2 (mul_nonneg (sq_nonneg _) hR.1)
      positivity
    · push_cast
      exact div_le_div_of_nonneg_right (Int.floor_le _) hq0.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Int.le_floor.2 (hχ i)) (Nat.cast_nonneg q)
  refine ⟨gm, h0, hle, fun g hg => ?_⟩
  obtain ⟨c, hc, hint, hjet⟩ := exists_comb (TWO.algVF (V := V) (F := F)) y.v
    (fun x => (TWO.v_of_V y.v y.hϖ y.hv x).1) n (fun i => S i * (w⁻¹).val) hsp g hg
  refine ⟨∑ i, c i • θ i, _, nuGe_sum _ _ _ fun i _ => ?_,
    ⟨l, c, σ, f, fun i => S i * (w⁻¹).val, r, hexp, secLin_comb c hθ, hr,
      fun i => ⟨S i, hS i, by rw [← hw', Units.inv_mul_cancel_right]⟩, rfl⟩, hint, hjet⟩
  have h2 := NuGe.smul y.Q (q := 0) (hc i) ((isSmul_iff _ _ _).2 rfl)
    (nuGe_of_class y.hϖ y.hQ y.hv (by omega) (hθ i) (χ i) (hsupp i))
  exact NuGe.mono y.Q h2 (by have := hge i; linarith)
end GlobalTheory.GermJets
