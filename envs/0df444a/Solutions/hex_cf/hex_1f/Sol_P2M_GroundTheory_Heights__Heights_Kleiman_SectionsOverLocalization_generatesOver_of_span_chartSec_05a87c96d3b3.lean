-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_of_span_chartSec_05a87c96d3b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:09.871159+00:00
-- url     : https://prove2.me/submissions/1481a6e6-a538-4c4a-aec7-9b1817e52b13

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
import Theorems.hex_82.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_common_denom_locIn_9078e1fe0280
import Theorems.hex_a8.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_ne_one_of_mem_locIn_2ff4dc81da5b
import Theorems.hex_c1.hex_e3.Thm_GroundTheory_Arith_Toric_IsRationalPolyhedral_sup
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_d8.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFDegree_equiv_3b6592683a09
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_6a.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_genInv_add_baseDeg_59eeac072240
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_29.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_iff_charts_20f006d7ccd3
import Theorems.hex_d7.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_Generated_equiv_67711faab90f
import Theorems.hex_6e.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_GradedMod_equiv_bab59235570c
import Theorems.hex_e4.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_IsGradedHom_equiv_a15063e9bd3b
import Theorems.hex_f3.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_PrimeFiltration_equiv_055a468f012b
import Theorems.hex_13.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_bundleA_equiv_9a6f65d8882f
import Theorems.hex_41.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_chartRingI_equiv_6c221ab935ac
import Theorems.hex_91.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_chartRing_equiv_3295007ad279
import Theorems.hex_16.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_dimCl_equiv_c39cbd206b03
import Theorems.hex_07.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lineX_equiv_6acfbe997019
import Theorems.hex_c3.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lmul_equiv_a9ac80d74948
import Theorems.hex_aa.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lpow_equiv_da141a3f94b8
import Theorems.hex_70.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_polyGraded_equiv_07714b7c3c16
import Theorems.hex_a7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_secs_equiv_51d02eb19002
import Theorems.hex_6f.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_twist_equiv_61178bbb85a9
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω]
  {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀) (β : K → ℤ) {n : ℕ}
    (η : Fin n → Ω) (hη : ∀ j, η j ∈ secOver S y β)
    (hspan : ∀ I : Kleiman.Chart (baseVec y k₀ e),
      (Submodule.span (Kleiman.chartRing S (baseVec y k₀ e) I) (Set.range η) : Set Ω) =
        chartSecOver S y k₀ e β I) :
    GeneratesOver S y β η := by
  classical
  intro c hc
  have hg : ∀ j, η j * genInv y β c ∈ chartRingOver S y c := fun j =>
    (mem_secOver_iff_charts y β (η j)).mp (hη j) c hc
  let g : Fin n → chartRingOver S y c := fun j => ⟨_, hg j⟩
  suffices hL : Ideal.span (Set.range g) = ⊤ by
    obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hL)
    refine ⟨fun j => u j, fun j => (u j).2, ?_⟩
    have h1 := congrArg Subtype.val hu
    push_cast at h1
    exact h1
  by_contra hne
  obtain ⟨q, hq, hLq⟩ := Ideal.exists_le_maximal _ hne
  have hqp : q.IsPrime := hq.isPrime
  have hgq : ∀ j, g j ∈ q := fun j => hLq (Ideal.subset_span ⟨j, rfl⟩)
  have hzmem : IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y c) q ∈
      IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) := by
    rw [← hy.2]
    exact ⟨c, hc, q, hqp, rfl⟩
  obtain ⟨c'', hc'', p', hp', hz⟩ := hzmem
  obtain ⟨a, rfl⟩ : ∃ a, c'' = fun _ => a := ⟨c'' (), funext fun u => by cases u; rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = e.symm i := ⟨e a, (e.symm_apply_apply a).symm⟩
  have hxi : baseVec y k₀ e i ≠ 0 := hc'' ()
  have hyi : y ⟨k₀, e.symm i⟩ ≠ 0 := hxi
  have hA : (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm i)) = ReciprocityTheory.ChartRestriction.G.Geo.chartRing S (baseVec y k₀ e) i := chartRingOver_oneBlock_base (S := S) (y := y) (e := e) i

  obtain ⟨f, hfp, hfA⟩ : ∃ f : (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm i)), f ∉ p' ∧ ∀ s : Σ k, ι k, (f : Ω) * (y s / y ⟨s.1, c s.1⟩) ∈ (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm i)) := by
    refine exists_common_denom_locIn (hp := hp') (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm i)) p' (fun s : Σ k, ι k => y s / y ⟨s.1, c s.1⟩) fun s => ?_
    rw [← hz]
    exact subset_locIn _ q (div_mem_chartRingOver c s.1 s.2)
  have hcR : chartRingOver S y c ≤ powMulMem (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm i)) (f : Ω) f.2 := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨1, by rw [pow_one]; exact hfA s⟩

  have hr : ∀ d : ∀ k, ι k, y ⟨k₀, e.symm i⟩ / y ⟨k₀, d k₀⟩ ∈ chartRingOver S y d := fun d =>
    div_mem_chartRingOver d k₀ (e.symm i)
  have hRB : ∀ d : ∀ k, ι k, (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm i)) ≤ powMulMem (chartRingOver S y d) _ (hr d) := by
    intro d
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨⟨⟩, a⟩, rfl⟩
    refine ⟨1, ?_⟩
    have key : (y ⟨k₀, e.symm i⟩ / y ⟨k₀, d k₀⟩) ^ 1 *
        (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀) ⟨(), a⟩ /
          IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀) ⟨(), e.symm i⟩) =
        y ⟨k₀, a⟩ / y ⟨k₀, d k₀⟩ := by
      change (y ⟨k₀, e.symm i⟩ / y ⟨k₀, d k₀⟩) ^ 1 * (y ⟨k₀, a⟩ / y ⟨k₀, e.symm i⟩) = _
      field_simp
    rw [key]
    exact div_mem_chartRingOver d k₀ a
  have hΦ : ∀ d : ∀ k, ι k, genInv y β d * (genInv y β c)⁻¹ ∈
      powMulMem (powMulMem (chartRingOver S y d) _ (hr d)) (f : Ω) (hRB d f.2) := by
    intro d
    have key : genInv y β d * (genInv y β c)⁻¹ = ∏ k, (y ⟨k, c k⟩ / y ⟨k, d k⟩) ^ β k := by
      unfold genInv
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [div_zpow, zpow_neg, zpow_neg, inv_inv, div_eq_mul_inv, mul_comm]
    rw [key]
    refine prod_mem fun k _ => zpow_mem_of_inv_mem _ ?_ ?_ (β k)
    · exact le_powMulMem _ _ (le_powMulMem _ _ (div_mem_chartRingOver d k (c k)))
    · rw [inv_div]
      exact powMulMem_mono (hRB d) f.2 (hcR (div_mem_chartRingOver c k (d k)))
  choose Nf hNf using hΦ
  have hN : ∀ d : ∀ k, ι k, ∃ n', (y ⟨k₀, e.symm i⟩ / y ⟨k₀, d k₀⟩) ^ n' *
      ((f : Ω) ^ (Finset.univ.sup Nf) * (genInv y β d * (genInv y β c)⁻¹)) ∈ chartRingOver S y d := by
    intro d
    exact pow_mul_mem_of_le _ (hRB d f.2) (Finset.le_sup (Finset.mem_univ d)) (hNf d)
  choose nf hnf using hN
  set Nt := Finset.univ.sup Nf
  set nt := Finset.univ.sup nf

  have hsec : (f : Ω) ^ Nt * (genInv y β c)⁻¹ ∈ chartSecOver S y k₀ e β (Kleiman.singleChart hxi) := by
    refine ⟨nt, (mem_secOver_iff_charts y _ _).mpr fun d hd => ?_⟩
    change _ * genInv y _ d ∈ _
    rw [genInv_add_baseDeg β _ hd]
    have hxP : Kleiman.xProd (Kleiman.singleChart hxi) = y ⟨k₀, e.symm i⟩ := by
      simp [Kleiman.xProd, Kleiman.singleChart, IndefiniteRowSideFullHecke.Kleiman2.blockVec]
    have hcard : (Kleiman.singleChart hxi).1.card = 1 := by simp [Kleiman.singleChart]
    rw [hxP, hcard]
    have key : y ⟨k₀, e.symm i⟩ ^ nt * ((f : Ω) ^ Nt * (genInv y β c)⁻¹) *
        (genInv y β d * y ⟨k₀, d k₀⟩ ^ (-((nt * 1 : ℕ) : ℤ))) =
        (y ⟨k₀, e.symm i⟩ / y ⟨k₀, d k₀⟩) ^ nt *
          ((f : Ω) ^ Nt * (genInv y β d * (genInv y β c)⁻¹)) := by
      rw [mul_one, zpow_neg, zpow_natCast, div_pow]
      have := hd k₀
      field_simp
    rw [key]
    exact pow_mul_mem_of_le _ (hr d) (Finset.le_sup (Finset.mem_univ d)) (hnf d)
  rw [← hspan] at hsec
  obtain ⟨a', ha'⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.mp hsec

  have hf0 : (f : Ω) ≠ 0 := by
    intro h0
    exact hfp (by rw [show f = 0 from Subtype.ext h0]; exact p'.zero_mem)
  have hgc0 : genInv y β c ≠ 0 := genInv_ne_zero β hc
  have hAI : Kleiman.chartRing S (baseVec y k₀ e) (Kleiman.singleChart hxi) = (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm i)) := by
    rw [hA, TranslateEq.chartRing.equiv S (baseVec y k₀ e) hxi]
  have hζ : ∀ j, ((a' j : Ω) * ((f : Ω) ^ Nt)⁻¹) ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y c) q := by
    intro j
    rw [hz]
    refine Subring.subset_closure ⟨⟨a' j, hAI ▸ (a' j).2⟩, f ^ Nt, fun h => hfp (hp'.mem_of_pow_mem _ h), ?_⟩
    simp [div_eq_mul_inv]
  apply sum_ne_one_of_mem_locIn _ q _ hζ g hgq
  have hsum : ∑ j, (a' j : Ω) * η j = (f : Ω) ^ Nt * (genInv y β c)⁻¹ := by
    rw [← ha']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul]
  calc ∑ j, (a' j : Ω) * ((f : Ω) ^ Nt)⁻¹ * ((g j : chartRingOver S y c) : Ω)
      = ((f : Ω) ^ Nt)⁻¹ * genInv y β c * ∑ j, (a' j : Ω) * η j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        show (a' j : Ω) * _ * (η j * genInv y β c) = _
        ring
    _ = 1 := by
        rw [hsum]
        field_simp
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
