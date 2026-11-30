-- Prove2me | solution 1 for GlobalTheory.ArcQ.eval_factors_through_cdvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:02:24.733748+00:00
-- url     : https://prove2.me/submissions/de029fe3-a34a-4d8b-8b08-18dfac71662c

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFactorOfMemRange
import Theorems.hex_d4.hex_75.Thm_GlobalTheory_ArcQ_tsum_mem_range_of_norm_cut
import Theorems.hex_cb.hex_2c.Thm_GlobalTheory_ArcQ_exists_factor_of_mem_range
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.ArcQ
namespace GlobalTheory.ArcQ
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Tv T' : CDVR) (ϖ : Tv.V) (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (ιT : Tv.Fr →+* K) (j : Tv.V →+* T'.V) (i' : T'.Fr →+* K), ϖ ≠ 0 → (∀ v, i' (algebraMap T'.V T'.Fr (j v)) = ιT (algebraMap Tv.V Tv.Fr v)) → (∀ x : T'.Fr, ‖i' x‖ ≤ 1 ↔ x ∈ Set.range (algebraMap T'.V T'.Fr)) → ∀ (t : T'.V) (Y : ArcLt Dw → T'.V) (ev : ArcSR Dw Tv.V ϖ →+* K), ‖i' (algebraMap T'.V T'.Fr t)‖ < 1 → (∀ p : PowerSeries Tv.V, ev (arcιR Dw Tv.V ϖ p) = ∑' k : ℕ, ιT (algebraMap Tv.V Tv.Fr (PowerSeries.coeff k p)) * i' (algebraMap T'.V T'.Fr t) ^ k) → (∀ x, ev (arcXR Dw Tv.V ϖ x) = i' (algebraMap T'.V T'.Fr (Y x))) → ∃ (e₀ : PowerSeries Tv.V →+* T'.V) (e₁ : ArcSR Dw Tv.V ϖ →+* T'.Fr), e₀.comp (PowerSeries.C (R := Tv.V)) = j ∧ e₁.comp (arcιR Dw Tv.V ϖ) = (algebraMap T'.V T'.Fr).comp e₀ ∧ (∀ x, e₁ (arcXR Dw Tv.V ϖ x) = algebraMap T'.V T'.Fr (Y x)) ∧ i'.comp e₁ = ev := by
  intro E _ _ _ H Dw Tv T' ϖ K _ _ _ ιT j i' _ hj hn t Y ev ht hp hX
  have hinj : Function.Injective (i'.comp (algebraMap T'.V T'.Fr)) :=
    i'.injective.comp (IsFractionRing.injective T'.V T'.Fr)
  have h0 : ∀ p : PowerSeries Tv.V,
      ∃ b, (i'.comp (algebraMap T'.V T'.Fr)) b = (ev.comp (arcιR Dw Tv.V ϖ)) p := by
    intro p
    obtain ⟨L, hL⟩ := tsum_mem_range_of_norm_cut T' i' hn t ht (fun k => j (PowerSeries.coeff k p))
    refine ⟨L, ?_⟩
    simp only [RingHom.comp_apply]
    rw [hL, hp]
    simp only [hj]
  obtain ⟨e₀, he₀⟩ := exists_factor_of_mem_range _ _ hinj h0
  have hpoly : ∀ a : MvPolynomial (ArcLt Dw) (PowerSeries Tv.V),
      ev (algebraMap _ (ArcSR Dw Tv.V ϖ) a) ∈ i'.fieldRange := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C p =>
      obtain ⟨b, hb⟩ := h0 p
      exact ⟨_, hb⟩
    | add p q hp' hq' => rw [map_add, map_add]; exact add_mem hp' hq'
    | mul_X p x hp' =>
      rw [map_mul (algebraMap _ (ArcSR Dw Tv.V ϖ)) p, map_mul ev]
      exact mul_mem hp' ⟨_, (hX x).symm⟩
  have h1 : ∀ z : ArcSR Dw Tv.V ϖ, ∃ b, i' b = ev z := by
    intro z
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj
      (Submonoid.powers (MvPolynomial.C (PowerSeries.C ϖ * PowerSeries.X) * arcDetR Dw Tv.V)) z
    have hu := (IsLocalization.map_units (ArcSR Dw Tv.V ϖ) s).map ev
    have hz' := congrArg ev hz
    rw [map_mul ev] at hz'
    have : ev z ∈ i'.fieldRange := by
      rw [eq_div_of_mul_eq hu.ne_zero hz']
      exact div_mem (hpoly _) (hpoly _)
    exact this
  obtain ⟨e₁, he₁⟩ := exists_factor_of_mem_range _ _ i'.injective h1
  refine ⟨e₀, e₁, ?_, ?_, fun x => ?_, he₁⟩
  · refine RingHom.ext fun v => hinj ?_
    have h2 := RingHom.congr_fun he₀ (PowerSeries.C v)
    simp only [RingHom.comp_apply] at h2 ⊢
    rw [h2, hp, tsum_eq_single 0, hj]
    · simp
    · intro k hk
      simp [PowerSeries.coeff_C, hk]
  · refine RingHom.ext fun p => i'.injective ?_
    have h2 := RingHom.congr_fun he₀ p
    have h3 := RingHom.congr_fun he₁ (arcιR Dw Tv.V ϖ p)
    simp only [RingHom.comp_apply] at h2 h3 ⊢
    rw [h2, h3]
  · apply i'.injective
    rw [← hX x]
    exact RingHom.congr_fun he₁ _
end GlobalTheory.ArcQ
