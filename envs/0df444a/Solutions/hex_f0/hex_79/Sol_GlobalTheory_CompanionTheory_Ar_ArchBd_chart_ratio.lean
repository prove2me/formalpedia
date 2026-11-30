-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ArchBd.chart_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:55:38.683396+00:00
-- url     : https://prove2.me/submissions/d3e40b20-5004-4813-86f1-f57ee63b088c

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound
import Theorems.hex_26.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_scaled_homog
import Theorems.hex_35.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_zpow_factor_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution {F : Type} [Field F] (x : (Σ k, ι k) → F) (c : ∀ k, ι k) (hx : ∀ k, x ⟨k, c k⟩ ≠ 0)
    (a : K → ℤ) (dg dh : K → ℕ) (g h : MRing ι) (hg : IsMultiHomog g dg) (hh : IsMultiHomog h dh)
    (hd : ∀ k, (dg k : ℤ) = dh k + a k) (s : F) (e : aeval x g = s * aeval x h) :
    aeval (chartVec x c) g = s * (∏ k, x ⟨k, c k⟩ ^ (-a k)) * aeval (chartVec x c) h := by
  have e₁ : aeval (chartVec x c) g = aeval x g * ∏ k, (x ⟨k, c k⟩)⁻¹ ^ dg k :=
    aeval_scaled_homog x (fun k => (x ⟨k, c k⟩)⁻¹) hg
  have e₂ : aeval (chartVec x c) h = aeval x h * ∏ k, (x ⟨k, c k⟩)⁻¹ ^ dh k :=
    aeval_scaled_homog x (fun k => (x ⟨k, c k⟩)⁻¹) hh
  have e₃ := zpow_factor_inv (a := dg) (b := dh) (fun k => x ⟨k, c k⟩) hx
  simp only [hd, add_sub_cancel_left] at e₃
  rw [e₁, e₂, e, ← e₃]
  ring
end GlobalTheory.CompanionTheory.Ar.ArchBd
