-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pullSecs_eq_39ef99acd68b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:21:34.583543+00:00
-- url     : https://prove2.me/submissions/d14b98a1-97a6-425c-b184-9c74932e0e13

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_78.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_subset_span_62479923ab8a
import Theorems.hex_6c.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mul_eq_one_of_le_a82d2ffb7297
import Theorems.hex_ad.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_sum_eq_one_344a24642dbe
import Theorems.hex_48.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_joinRing_le_0ad79c30e8f6
import Theorems.hex_d8.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_joinRing_98fb0740cae5
import Theorems.hex_e0.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing_9466de900539
import Theorems.hex_d2.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_joinRing_7bcd3fd5bcbe
import Theorems.hex_78.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_join_iff_4f88089f0426
import Theorems.hex_43.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pairRing_of_mem_domRing_4714af52f631
import Theorems.hex_b1.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_domRing_of_forall_1bd2c89f83f4
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_cc.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_div_mem_c2c12c00d66a
import Theorems.hex_6f.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_iff_graph_749c4c39b178
import Theorems.hex_a7.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_mem_twist_twistSys_iff_89a1717ba8b8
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s) :
    Kleiman.pullSecs x' Q.toSubSystem =
      secOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (graphVec x s))
        (IndefiniteRowSideFullHecke.Kleiman2.pullDeg (graphDeg n)) := by
  ext t
  rw [mem_secOver_join_iff]
  simp only [Kleiman.pullSecs, Submodule.mem_iInf]
  constructor
  · intro h i' i j hi' hi hj
    have ht := h i hi
    clear h
    induction ht using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, l, hl, rfl⟩ := hz
      have hb' : b ∈ joinRing S x' x s i' i j :=
        pairRing_le_joinRing s i' i j (mem_pairRing_of_mem_domRing hi' hi hb)
      have hl' := graphRing_le_joinRing (x' := x') s i' hi j ((mem_sub_iff_graph Q n s hgen hi l).mp hl j hj)
      rw [mul_assoc]
      exact Subalgebra.mul_mem _ hb' hl'
    | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
    | add u v _ _ hu hv => rw [add_mul]; exact Subalgebra.add_mem _ hu hv
    | smul r u _ hu =>
      rw [Algebra.smul_def, mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) hu
  · intro h i hi
    set I := Kleiman.singleChart hi with hIdef
    have hiI : i ∈ I.1 := Finset.mem_singleton_self i
    let g : Fin m → Ω := fun b => x i ^ (-n) * s b
    have hgQ : Submodule.span (Kleiman.chartRing S x I) (Set.range g) = Q.sub I := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        have hb : s b ∈ (Q.twist (Kleiman.twistSys S x n)).sub I := by
          rw [← hgen I]; exact Submodule.subset_span ⟨b, rfl⟩
        obtain ⟨y, hy, hyb⟩ := (TranslateEq.mem_twist_twistSys_iff Q.toSubSystem n I hiI (s b)).mp hb
        have : g b = y := by
          simp only [g, hyb, smul_eq_mul, zpow_neg]
          field_simp
        rw [SetLike.mem_coe, this]
        exact hy
      · intro y hy
        have hy' : x i ^ n * y ∈ Submodule.span (Kleiman.chartRing S x I) (Set.range s) := by
          rw [hgen I]
          exact (TranslateEq.mem_twist_twistSys_iff Q.toSubSystem n I hiI _).mpr ⟨y, hy, rfl⟩
        obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy'
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨a, ?_⟩
        simp only [g, Subalgebra.smul_def, smul_eq_mul] at ha ⊢
        have : ∑ b, (a b : Ω) * (x i ^ (-n) * s b) = x i ^ (-n) * ∑ b, (a b : Ω) * s b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        rw [this, ha, zpow_neg]
        field_simp
    obtain ⟨Q', hQ'⟩ := Q.invertible I
    rw [← hgQ] at hQ'
    obtain ⟨w, -, hgw, hsum⟩ := exists_sum_eq_one g Q' hQ'
    have hgdiv : ∀ b j, g b / g j = s b / s j := by
      intro b j
      simp only [g, zpow_neg]
      field_simp
    have hgt : ∀ j, t / g j = t * (x i ^ n * (s j)⁻¹) := by
      intro j
      simp only [g, zpow_neg]
      field_simp
    have htw : ∀ b, t * w b ∈ Kleiman.domRing S x x' i := by
      intro b
      refine mem_domRing_of_forall fun i' hi' => ?_
      have hAD : Kleiman.chartRing S x I ≤ pairRing S x' x i' i := chartRing_le_pairRing i' hi
      have hinv := mul_eq_one_of_le hAD _ Q' hQ'
      have hspan : Submodule.span (pairRing S x' x i' i)
          (Submodule.span (Kleiman.chartRing S x I) (Set.range g) : Set Ω) =
          Submodule.span (pairRing S x' x i' i) (Set.range g) := by
        apply le_antisymm
        · rw [Submodule.span_le]; exact span_subset_span hAD _
        · exact Submodule.span_mono Submodule.subset_span
      rw [hspan] at hinv
      have htD : t ∈ Submodule.span (pairRing S x' x i' i) (Set.range g) := by
        refine mem_span_of_div_mem _ _ g hinv (fun j => joinRing S x' x s i' i j) ?_ t ?_
        · intro j _
          refine joinRing_le s i' i j _ (fun a => ?_) (fun a => ?_) (fun b => ?_)
          · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)))
          · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))
          · rw [← hgdiv]
            exact Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
        · intro j hj
          have hsj : s j ≠ 0 := by
            intro h0; apply hj; simp [g, h0]
          rw [hgt]
          exact h i' i j hi' hi hsj
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp htD
      rw [← hc, Finset.sum_mul]
      refine Subalgebra.sum_mem _ fun a _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (c a).2 (hAD (hgw a b))
    have e : t = ∑ b, t * w b * g b := by
      calc t = t * ∑ b, g b * w b := by rw [hsum, mul_one]
        _ = ∑ b, t * w b * g b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    refine Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨t * w b, htw b, g b, ?_, rfl⟩
    rw [← hgQ]
    exact Submodule.subset_span ⟨b, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
