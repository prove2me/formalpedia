-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.orderAt_one_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T17:31:52.360484+00:00
-- url     : https://prove2.me/submissions/81c51a7a-b752-4cf4-b733-cd820bf669b2

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
variable {L : Lat ξ E} {σ : E} {ϖ : Ω} {M M' : ℕ} {a a' : ℤ} {p : Cpt ξ}
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : OrderAt L σ ϖ 1 0 p ↔ σ ≠ 0 ∧ L p = Submodule.span (regAt ξ p) {σ} := by
  refine ⟨fun h => ⟨h.ne_zero one_ne_zero, ?_⟩, fun ⟨h0, h⟩ => ⟨σ, 1, h0, h, (one_smul _ _).symm, by
    simpa using ZUnit.one⟩⟩
  obtain ⟨e, c, -, hL, rfl, h⟩ := h
  rw [pow_one, zpow_zero, div_one] at h
  rw [hL]
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  · exact ⟨⟨c⁻¹, h.2.2⟩, by
      change c⁻¹ • c • e = e
      rw [inv_smul_smul₀ h.1]⟩
  · exact ⟨⟨c, h.2.1⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Flat
