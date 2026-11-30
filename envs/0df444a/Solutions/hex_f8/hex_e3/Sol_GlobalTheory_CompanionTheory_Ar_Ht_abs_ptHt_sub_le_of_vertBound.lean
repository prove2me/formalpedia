-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.abs_ptHt_sub_le_of_vertBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:46:42.36294+00:00
-- url     : https://prove2.me/submissions/fd228371-fcf8-470b-b486-38cf1f6540de

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Definitions.hex_bf.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalBoundHeightCompare
import Theorems.hex_03.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Ht_UnitHt_hasVal_inv_section
import Theorems.hex_9b.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Ht_UnitHt_ptHt_neg
import Theorems.hex_4e.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_height_ge_of_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Ht.UnitHt
namespace GlobalTheory.CompanionTheory.Ar.Ht
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (d : ℕ), IsArithVar (mCoordIdeal y) d → Birational y → ∀ (a : K → ℤ) (u : Ω) (c : ℝ), VertBound y a u c → ∀ (φ : ((Σ k, ι k) → ℂ) → ℝ) (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L (mCoordIdeal y), ∀ val : L, val ≠ 0 → HasVal y a u w val → |ptHt (fun k => (a k : ℝ)) φ L w - (Module.finrank ℚ L : ℝ)⁻¹ * ∑ σ : L →+* ℂ, (φ (fun p => σ (w p)) - Real.log ‖σ val‖)| ≤ c := by
  intro K _ ι _ Ω _ y d hAr hB a u c hV φ L _ _ w hw val hv hval
  obtain ⟨hu, q, m, hq, hm, hlog, h1, h2⟩ := hV
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : Real.log m / q ≤ c := by
    rw [div_le_iff₀ hq']
    linarith
  have b₁ := SecLow.height_ge_of_section K ι Ω y d hAr hB a u q m hq hm h1 φ L w hw val hv hval
  have b₂ := SecLow.height_ge_of_section K ι Ω y d hAr hB (-a) u⁻¹ q m hq hm h2 (fun z => -φ z) L w hw val⁻¹
    (inv_ne_zero hv) (hasVal_inv_section hu hw hv hval)
  rw [ptHt_neg] at b₂
  have e : ∑ σ : L →+* ℂ, (-φ (fun p => σ (w p)) - Real.log ‖σ val⁻¹‖) =
      -∑ σ : L →+* ℂ, (φ (fun p => σ (w p)) - Real.log ‖σ val‖) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_inv₀, norm_inv, Real.log_inv]
    ring
  rw [e, mul_neg] at b₂
  rw [abs_le]
  constructor <;> linarith
end GlobalTheory.CompanionTheory.Ar.Ht
