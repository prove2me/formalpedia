-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocVal.isVal_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:13:21.204673+00:00
-- url     : https://prove2.me/submissions/e979bac3-5121-41ff-8a34-135ef835cb2a

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Theorems.hex_65.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_X
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
import Theorems.hex_e6.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_aeval_ne_zero_of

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
theorem _root_.solution (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) {a : K → ℤ} {s : Ω} {v : ℂ}
    {C : ∀ k, ι k} (hv : Small.HasVal y a s w v) (hC : ∀ k, w ⟨k, C k⟩ ≠ 0) :
    IsVal y w (s * ∏ k, y ⟨k, C k⟩ ^ (-a k)) (v * ∏ k, w ⟨k, C k⟩ ^ (-a k)) := by
  obtain ⟨dg, dh, g, h, hg, hh, hd, hy, hn, hval⟩ := hv
  have hyC : ∀ k, y ⟨k, C k⟩ ≠ 0 := fun k => by
    have := aeval_ne_zero_of hw (homog_X k (C k)) (by simpa using hC k)
    simpa using this
  have eW : ∀ e : K → ℕ, aeval w (∏ k, (X ⟨k, C k⟩ : MRing ι) ^ e k) = ∏ k, w ⟨k, C k⟩ ^ e k := by
    intro e; simp [map_prod]
  have eY : ∀ e : K → ℕ, aeval y (∏ k, (X ⟨k, C k⟩ : MRing ι) ^ e k) = ∏ k, y ⟨k, C k⟩ ^ e k := by
    intro e; simp [map_prod]
  have shift : ∀ {F : Type} [Field F] (t : ∀ k, F), (∀ k, t k ≠ 0) →
      (∏ k, t k ^ (-a k)) * ∏ k, t k ^ dg k = ∏ k, t k ^ dh k := by
    intro F _ t ht
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_natCast (t k) (dg k), ← zpow_natCast (t k) (dh k), ← zpow_add₀ (ht k), hd k]
    congr 1
    ring
  have hG : IsMultiHomog (g * ∏ k, (X ⟨k, C k⟩ : MRing ι) ^ dh k) (dg + dh) :=
    homog_mul hg (homog_coordProd C dh)
  have hH : IsMultiHomog (h * ∏ k, (X ⟨k, C k⟩ : MRing ι) ^ dg k) (dg + dh) := by
    have := homog_mul hh (homog_coordProd C dg)
    rwa [add_comm] at this
  refine ⟨dg + dh, _, _, hG, hH, ?_, ?_, ?_⟩
  · rw [map_mul, eW]
    exact mul_ne_zero hn (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hC k))
  · rw [map_mul, map_mul, eY, eY, hy, ← shift (fun k => y ⟨k, C k⟩) hyC]
    ring
  · rw [map_mul, map_mul, eW, eW, hval, ← shift (fun k => w ⟨k, C k⟩) hC]
    ring
end GlobalTheory.CompanionTheory.Ar.LocVal
