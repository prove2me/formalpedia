-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_pullSecs_of_mem_secOver_1fcd696a54fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:02:24.090383+00:00
-- url     : https://prove2.me/submissions/458bf53e-160b-47dd-9b17-0a6142d90afa

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf
import Theorems.hex_e0.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_self_mem_fracSub_7c309b449b26
import Theorems.hex_15.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_of_forall_fracSub_09382e76e5ce
import Theorems.hex_71.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_joinRing_le_5ae79d3b663f
import Theorems.hex_23.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_secOver_join_iff_bf2b942e3a71
import Theorems.hex_ef.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_pow_mul_inv_mem_latOf_8b7d53045197
import Theorems.hex_c6.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_sub_iff_latOf_49fd8c09f349
import Theorems.hex_c9.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_chart__9df30e598757
import Theorems.hex_77.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_chart__421eeea4bdb5
import Theorems.hex_1d.hex_cc.Thm_GroundTheory_Arith_Toric_IsRationalPolyhedral_fg
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_e0.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing_9466de900539
import Theorems.hex_ad.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_sum_eq_one_344a24642dbe
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_48.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_joinRing_le_0ad79c30e8f6
import Theorems.hex_b1.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_domRing_of_forall_1bd2c89f83f4
import Theorems.hex_78.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_join_iff_4f88089f0426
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
  {y₁ : (Σ k, ι₁ k) → Ω} {y₀ : (Σ k, ι₀ k) → Ω} {k₀ : K₀} {N N' : ℕ} {e : ι₀ k₀ ≃ Fin (N + 1)}
  {x' : Fin (N' + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
theorem _root_.solution [IsNoetherianRing S] (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y₀ k₀)
    (hsame : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y₁ (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x')) (β : K₀ → ℤ)
    (Q : Kleiman.LineBundle S (baseVec y₀ k₀ e))
    (hQ : ∀ c : ℤ, (Q.twist (Kleiman.twistSys S (baseVec y₀ k₀ e) c)).secs =
      secOver S y₀ (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀))
    (t : Ω) (ht : t ∈ secOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec y₁ y₀) (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β)) :
    t ∈ Kleiman.pullSecs x' Q.toSubSystem := by
  rw [mem_secOver_join_iff] at ht
  simp only [Kleiman.pullSecs, Submodule.mem_iInf]
  intro i hi
  obtain ⟨m, g, hgQ⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (Q.fg (Kleiman.singleChart hi))
  obtain ⟨Q', hQ'⟩ := Q.invertible (Kleiman.singleChart hi)
  have hlw : ∀ l ∈ Q.sub (Kleiman.singleChart hi), ∀ w ∈ Q',
      l * w ∈ Kleiman.chartRing S (baseVec y₀ k₀ e) (Kleiman.singleChart hi) := by
    intro l hl w hw
    have h := Submodule.mul_mem_mul hl hw
    rw [hQ', Submodule.mem_one] at h
    obtain ⟨r, hr⟩ := h
    rw [← hr]
    exact r.2
  have hg : ∀ b, g b ∈ Q.sub (Kleiman.singleChart hi) := fun b => by
    rw [← hgQ]; exact Submodule.subset_span ⟨b, rfl⟩
  rw [← hgQ] at hQ'
  obtain ⟨w, hwQ, -, hsum⟩ := exists_sum_eq_one g Q' hQ'
  have htw : ∀ b, t * w b ∈ Kleiman.domRing S (baseVec y₀ k₀ e) x' i := by
    intro b
    refine mem_domRing_of_forall fun i' hi' => ?_
    refine mem_of_forall_fracSub _ _ fun P _ => ?_
    obtain ⟨c₁, hc₁, h1⟩ := exists_chart₁ (y₀ := y₀) (e := e) hsame hi' i P
    obtain ⟨f, hf0, d, hd, hdle, h0, hinv⟩ := exists_chart₀ (x' := x') hy i' hi P
    obtain ⟨n, hn⟩ := exists_pow_mul_inv_mem_latOf (S := S) (y₀ := y₀) β i f hdle
    have hlwb := chartRing_le_pairRing (x' := x') i' hi
      (hlw _ ((mem_sub_iff_latOf hy β Q hQ hi _).mpr hn) (w b) (hwQ b))
    have htd := joinRing_le c₁ d _ h1 h0 (ht c₁ d hc₁ hd)
    have hG := genInv_ne_zero β hd
    have e1 : t * w b =
        t * genInv y₀ β d * ((f : Ω) ^ n * (genInv y₀ β d)⁻¹ * w b) * ((f : Ω) ^ n)⁻¹ := by
      field_simp
    rw [e1]
    exact mul_mem (mul_mem htd (self_mem_fracSub _ P hlwb)) (hinv n)
  have e : t = ∑ b, t * w b * g b := by
    calc t = t * ∑ b, g b * w b := by rw [hsum, mul_one]
      _ = ∑ b, t * w b * g b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  exact Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨t * w b, htw b, g b, hg b, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
