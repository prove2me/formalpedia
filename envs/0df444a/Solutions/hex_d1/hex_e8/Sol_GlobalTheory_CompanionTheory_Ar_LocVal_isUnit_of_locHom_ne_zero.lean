-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocVal.isUnit_of_locHom_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:58:41.339318+00:00
-- url     : https://prove2.me/submissions/d81a3528-12a3-4f67-ac57-1c4f3b84cc85

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Theorems.hex_e6.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_aeval_ne_zero_of
import Theorems.hex_53.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_mem_locRing_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocVal
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ)
variable {y w}
namespace GlobalTheory.CompanionTheory.Ar.LocVal
theorem _root_.solution (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) (a : locRing y w)
    (ha : locHom hw a ≠ 0) : IsUnit a := by
  have ha' : locVal a ≠ 0 := ha
  obtain ⟨d, g, h, hg, hh, hn, hy, hv⟩ := isVal_locVal a
  have hgw : aeval w g ≠ 0 := by rw [hv]; exact mul_ne_zero ha' hn
  have hgy : aeval y g ≠ 0 := aeval_ne_zero_of hw hg hgw
  have ha0 : (a : Ω) ≠ 0 := fun h0 => hgy (by rw [hy, h0, zero_mul])
  have hinv : IsVal y w (a : Ω)⁻¹ (locVal a)⁻¹ :=
    ⟨d, h, g, hh, hg, hgw, by rw [hy]; field_simp, by rw [hv]; field_simp⟩
  refine IsUnit.of_mul_eq_one ⟨(a : Ω)⁻¹, mem_locRing_of hinv⟩ ?_
  exact Subtype.ext (mul_inv_cancel₀ ha0)
end GlobalTheory.CompanionTheory.Ar.LocVal
