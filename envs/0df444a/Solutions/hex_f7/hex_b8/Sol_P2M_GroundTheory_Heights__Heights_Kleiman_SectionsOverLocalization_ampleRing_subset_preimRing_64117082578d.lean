-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ampleRing_subset_preimRing_64117082578d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:50:31.648131+00:00
-- url     : https://prove2.me/submissions/48d8718a-7954-49b5-b844-cb79c7dc9826

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
import Theorems.hex_8f.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_sub_iff_graph_3c139aa34853
import Theorems.hex_f8.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_graphDeg_exp_941c7880ed8a
import Theorems.hex_28.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_graph_05f7a0ac254f
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_22.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_eta_34f82f9271e8
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_81.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_graph_0ffb398eefa9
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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) (D : Kleiman.AmpleData S x Q) {j : Fin (D.r + 1)} (hj : D.h j ≠ 0) :
    Kleiman.ampleRing Q.toSubSystem D.m (D.h j) ⊆
      (IndefiniteRowSideFullHecke.Kleiman2.preimRing S (graphVec x s) D.h j : Set Ω) := by
  intro f hf
  show f ∈ IndefiniteRowSideFullHecke.Kleiman2.preimRing S (graphVec x s) D.h j
  simp only [IndefiniteRowSideFullHecke.Kleiman2.preimRing, Algebra.mem_iInf]
  intro c hc
  obtain ⟨i, j', rfl⟩ : ∃ (i : Fin (N + 1)) (j' : Fin m), c = graphChart i j' :=
    ⟨c (Sum.inl ()), c (Sum.inr ()), graphChart_eta c⟩
  have hi : x i ≠ 0 := hc (Sum.inl ())
  have hj' : s j' ≠ 0 := hc (Sum.inr ())
  set R := chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec (graphVec x s) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock D.h))
    (IndefiniteRowSideFullHecke.Kleiman2.joinChart (graphChart i j') fun _ => j) with hRdef
  have hgR : graphRing S x s i j' ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨⟨⟩ | ⟨⟩, a⟩, rfl⟩
    · exact Algebra.subset_adjoin ⟨⟨Sum.inl (Sum.inl ()), a⟩, rfl⟩
    · exact Algebra.subset_adjoin ⟨⟨Sum.inl (Sum.inr ()), a⟩, rfl⟩
  have hhR : ∀ l, D.h l / D.h j ∈ R := fun l => Algebra.subset_adjoin ⟨⟨Sum.inr (), l⟩, rfl⟩
  have hcc : x i ^ n * (s j')⁻¹ ≠ 0 := mul_ne_zero (zpow_ne_zero n hi) (inv_ne_zero hj')
  have hinv : (D.h j * (x i ^ n * (s j')⁻¹) ^ D.m)⁻¹ ∈ R := by
    obtain ⟨u, hu, hsum⟩ := generatesOver_graph Q n s hgen D (graphChart i j') hc
    rw [prod_graph, pow_graphDeg_exp] at hsum
    have : (D.h j * (x i ^ n * (s j')⁻¹) ^ D.m)⁻¹ = ∑ l, u l * (D.h l / D.h j) := by
      rw [← mul_one (D.h j * (x i ^ n * (s j')⁻¹) ^ D.m)⁻¹, ← hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have : (x i ^ n * (s j')⁻¹) ^ D.m ≠ 0 := pow_ne_zero _ hcc
      field_simp
    rw [this]
    exact Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (hgR (hu l)) (hhR l)
  obtain ⟨M, hM⟩ := Set.mem_iInter.mp hf (Kleiman.singleChart hi)
  have h1 := (mem_pow_sub_iff_graph Q n s hgen hi _ _).mp hM j' hj'
  have : f = f * D.h j ^ M * (x i ^ n * (s j')⁻¹) ^ (D.m * M) *
      ((D.h j * (x i ^ n * (s j')⁻¹) ^ D.m)⁻¹) ^ M := by
    have hne : D.h j * (x i ^ n * (s j')⁻¹) ^ D.m ≠ 0 := mul_ne_zero hj (pow_ne_zero _ hcc)
    have key : D.h j ^ M * ((x i ^ n * (s j')⁻¹) ^ D.m) ^ M *
        ((D.h j * (x i ^ n * (s j')⁻¹) ^ D.m)⁻¹) ^ M = 1 := by
      rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hne, one_pow]
    calc f = f * 1 := (mul_one f).symm
      _ = _ := by rw [← key, pow_mul]; ring
  rw [this]
  exact Subalgebra.mul_mem _ (hgR h1) (Subalgebra.pow_mem _ hinv _)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
