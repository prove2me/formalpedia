-- Prove2me | solution 1 for GlobalTheory.PsType.triv_ev_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:12.329322+00:00
-- url     : https://prove2.me/submissions/5e8171eb-e0ba-4d64-9769-a6a74b69680a

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
import Theorems.hex_29.hex_7c.Thm_GlobalTheory_PsType_triv_mul
import Theorems.hex_a0.hex_34.Thm_GlobalTheory_PsType_triv_inv
import Theorems.hex_2a.hex_b2.Thm_GlobalTheory_PsType_triv_isOpen_isClosed
import Theorems.hex_e0.hex_85.Thm_GlobalTheory_PsType_ev_mul
import Theorems.hex_f0.hex_6e.Thm_GlobalTheory_PsType_ev_congr
import Theorems.hex_d0.hex_19.Thm_GlobalTheory_PsType_ev_of_triv_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
namespace GlobalTheory.PsType
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], (∀ (χ : kˣ →* ℂˣ) (x y : k), valuation k y ≤ valuation k x → Triv χ x → Triv χ y) ∧ (∀ (χ : kˣ →* ℂˣ) (x y : k), Triv χ x → Triv χ y → Triv χ (x + y)) ∧ (∀ χ : kˣ →* ℂˣ, Triv χ 0) ∧ (∀ (χ η : kˣ →* ℂˣ) (x : k), Triv χ x → Triv η x → Triv (χ * η) x) ∧ (∀ (χ : kˣ →* ℂˣ) (x : k), Triv χ x → Triv χ⁻¹ x) ∧ (∀ χ : kˣ →* ℂˣ, IsSmoothChar χ → IsOpen {x : k | Triv χ x} ∧ IsClosed {x : k | Triv χ x}) ∧ (∀ (χ : kˣ →* ℂˣ) (x y : k), valuation k x = 1 → valuation k y = 1 → ev χ (x * y) = ev χ x * ev χ y) ∧ (∀ (χ : kˣ →* ℂˣ) (x y : k), valuation k x = 1 → valuation k y = 1 → Triv χ (x - y) → ev χ x = ev χ y) ∧ (∀ (χ : kˣ →* ℂˣ) (x : k), Triv χ 1 → ev χ x = 1) := by
  intro k _ _ _ _
  exact ⟨fun χ x y h hx => triv_mono χ x y h hx, fun χ x y => triv_add χ x y, triv_zero,
    fun χ η x => triv_mul χ η x, fun χ x => triv_inv χ x, fun χ hχ => triv_isOpen_isClosed χ hχ,
    fun χ x y => ev_mul χ x y, fun χ x y => ev_congr χ x y, fun χ x => ev_of_triv_one χ x⟩
end GlobalTheory.PsType
