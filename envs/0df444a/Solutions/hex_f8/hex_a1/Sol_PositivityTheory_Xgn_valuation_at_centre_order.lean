-- Prove2me | solution 1 for PositivityTheory.Xgn.valuation_at_centre_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:07.397883+00:00
-- url     : https://prove2.me/submissions/444be528-f700-4664-83db-34c8d279e07d

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder
import Theorems.hex_2c.hex_c5.Thm_PositivityTheory_Xgn_ValuationOrder_valAt_comp
import Theorems.hex_d5.hex_a1.Thm_PositivityTheory_Xgn_ValuationOrder_valAt_unique
import Theorems.hex_32.hex_41.Thm_PositivityTheory_Xgn_ValuationOrder_valAt_mul
import Theorems.hex_72.hex_2a.Thm_PositivityTheory_Xgn_ValuationOrder_valAt_pow
import Theorems.hex_d3.hex_06.Thm_PositivityTheory_Xgn_ValuationOrder_ne_zero_of_valAt
import Theorems.hex_19.hex_3e.Thm_PositivityTheory_Xgn_ValuationOrder_exists_unit_val
import Theorems.hex_9e.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Flat_orderAt_iff_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory.Xgn.ValuationOrder
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (L : Lat ξ Ω) (σ ϖ : Ω) (M : ℕ) (a : ℤ) (V C : Type) [CommRing V] [IsLocalRing V] [Field C] [Algebra V C] (z : Spec (CommRingCat.of V) ⟶ X) (h : genPt ξ ⤳ centre z) (e : Ω) (γ π : C), IsCptGen ξ → OrderAt L σ ϖ M a ⟨centre z, h⟩ → L.IsGenAt ⟨centre z, h⟩ e → ValAt ξ (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z) (σ / e) γ → ValAt ξ (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z) ϖ π → π ≠ 0 → ∃ u : Vˣ, γ ^ M = π ^ a * algebraMap V C u := by
  intro X Ω _ ξ L σ ϖ M a V C _ _ _ _ z h e γ π hξ hord hgen hγ hπ hπ0
  have hu : unitAt ξ ⟨centre z, h⟩ ((σ / e) ^ M / ϖ ^ a) := (orderAt_iff_div hgen.1 hgen.2).1 hord
  obtain ⟨u, hval⟩ := exists_unit_val hξ hu
  have hc := valAt_comp (algebraMap V C) hγ.1 hval
  have hϖ : ϖ ≠ 0 := ne_zero_of_valAt hπ hπ0.isUnit
  have hM := valAt_pow hγ M
  refine ⟨u, ?_⟩
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · have h1 := valAt_mul (valAt_pow hπ n) hc
    rw [zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero n hϖ)] at h1
    rw [zpow_natCast]
    exact valAt_unique hξ hM h1
  · have h1 := valAt_mul hM (valAt_pow hπ n)
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul] at hc
    rw [← valAt_unique hξ h1 hc, zpow_neg, zpow_natCast]
    field_simp
end PositivityTheory.Xgn
