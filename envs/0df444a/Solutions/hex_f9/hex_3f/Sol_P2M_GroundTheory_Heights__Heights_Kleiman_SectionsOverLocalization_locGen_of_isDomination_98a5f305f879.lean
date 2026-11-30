-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_isDomination_98a5f305f879
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:46.504693+00:00
-- url     : https://prove2.me/submissions/913b4387-f623-48d3-a952-9a2139a9a4ed

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134
import Theorems.hex_ad.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_sum_eq_one_344a24642dbe
import Theorems.hex_ee.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_chartRing_6e2e5345f2b8
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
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
variable {N N' : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {x : Fin (N + 1) → Ω} {x' : Fin (N' + 1) → Ω}
    (hd : Kleiman.IsDomination S x x') : LocGen S x x' := by
  intro c hc p hp
  have := hp
  obtain ⟨Q', hQ'⟩ := hd.invertible (Kleiman.singleChart hc)
  have hA := chartRingOver_oneBlock_eq_chartRing (S := S) x' c hc
  obtain ⟨w, -, hwA, hsum⟩ := exists_sum_eq_one x Q' hQ'
  have hwB : ∀ a b, x a * w b ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c := fun a b => by
    rw [hA]; exact hwA a b
  let e : Fin (N + 1) → chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c := fun b => ⟨x b * w b, hwB b b⟩
  obtain ⟨i, hi⟩ : ∃ i, e i ∉ p := by
    by_contra hall
    push Not at hall
    apply hp.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c) = ∑ b, e b :=
      Subtype.ext (by simp [e, hsum])
    rw [h1]
    exact Ideal.sum_mem _ fun b _ => hall b
  have hei : (e i : Ω) ≠ 0 := coe_ne_zero_of_not_mem hi
  have hxi : x i ≠ 0 := fun h0 => hei (by simp [e, h0])
  have hwi : w i ≠ 0 := fun h0 => hei (by simp [e, h0])
  refine ⟨i, hxi, fun a => mem_locIn.mpr ⟨⟨x a * w i, hwB a i⟩, e i, hi, ?_⟩⟩
  simp only [e]
  field_simp
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
