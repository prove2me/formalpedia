-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.chart_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:04:20.146287+00:00
-- url     : https://prove2.me/submissions/9432f607-b05b-4f67-b038-5c1ac1253287

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Pub_NefRRModel_chart_finite
import Theorems.hex_22.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_valueSpan_le_313dbfd3a384


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
theorem _root_.solution {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1) (hb : Birational y)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) : chartRingQ y c = ⊤ := by
  have hfin := chart_finite hP c hc
  rw [eq_top_iff]
  intro s _
  obtain ⟨d, g, h, hg, hh, hh0, he⟩ := hb s
  obtain ⟨t₁, ht₁, e₁⟩ := SectionsDimZero.valueSpan_le y c hc d (Submodule.subset_span ⟨g, hg, rfl⟩)
  obtain ⟨t₂, ht₂, e₂⟩ := SectionsDimZero.valueSpan_le y c hc d (Submodule.subset_span ⟨h, hh, rfl⟩)
  rw [LinearMap.mulRight_apply] at e₁ e₂
  have hw : (∏ k, y ⟨k, c k⟩ ^ d k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)
  have ht0 : t₂ ≠ 0 := by
    rintro rfl
    exact hh0 (by rw [← e₂, zero_mul])
  have hs : s = t₁ * t₂⁻¹ := by
    rw [← e₁, ← e₂, ← mul_assoc] at he
    have := mul_right_cancel₀ hw he
    rw [this]; field_simp
  rw [hs]
  refine mul_mem ht₁ ?_
  have halg : IsAlgebraic ℚ (⟨t₂, ht₂⟩ : chartRingQ y c) := IsAlgebraic.of_finite ℚ _
  exact Subalgebra.inv_mem_of_algebraic (A := chartRingQ y c) (x := ⟨t₂, ht₂⟩)
    (halg.algHom (chartRingQ y c).val)
end GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
