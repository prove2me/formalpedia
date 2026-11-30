-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_mem_of_pow_mul_mem__8878a9087f36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:15.570138+00:00
-- url     : https://prove2.me/submissions/6d36a763-ffd9-45ae-a7f8-adc17e3b89a1

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace PositivityTheory.HtPt.KtwS.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (M : Submodule A Ω) {m : ℕ} (e : Fin m → A)
    (he : ∑ c, e c = 1) (t : Ω) (h : ∀ c, ∃ K : ℕ, (e c : Ω) ^ K * t ∈ M) : t ∈ M := by
  classical
  choose K hK using h
  let D : Ideal A := M.comap (LinearMap.toSpanSingleton A Ω t)
  have hspan : Ideal.span (Set.range e) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← he]
    exact Ideal.sum_mem _ fun c _ => Ideal.subset_span ⟨c, rfl⟩
  have hpow := Ideal.span_pow_eq_top _ hspan (∑ c, K c)
  have hle : Ideal.span ((fun a => a ^ (∑ c, K c)) '' Set.range e) ≤ D := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    have hc : K c ≤ ∑ c, K c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    show (LinearMap.toSpanSingleton A Ω t) (e c ^ ∑ c, K c) ∈ M
    rw [LinearMap.toSpanSingleton_apply, ← Nat.sub_add_cancel hc, pow_add, mul_smul]
    refine M.smul_mem _ ?_
    have := hK c
    rwa [Subalgebra.smul_def, smul_eq_mul, SubmonoidClass.coe_pow]
  rw [hpow] at hle
  have h1 := hle (Submodule.mem_top : (1 : A) ∈ ⊤)
  simpa [D] using h1
end PositivityTheory.HtPt.KtwS.SectionsOverLocalization
