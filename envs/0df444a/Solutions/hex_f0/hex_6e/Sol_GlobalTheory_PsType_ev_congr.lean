-- Prove2me | solution 1 for GlobalTheory.PsType.ev_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:42.700803+00:00
-- url     : https://prove2.me/submissions/3f1057fc-b8d2-4ea2-b876-a6e216abcf8f

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
import Theorems.hex_7e.hex_95.Thm_GlobalTheory_PsType_ev_of_val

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PsType
theorem _root_.solution (χ : kˣ →* ℂˣ) (x y : k) (hx : valuation k x = 1) (hy : valuation k y = 1)
    (h : Triv χ (x - y)) : ev χ x = ev χ y := by
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
  have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
  set u : kˣ := Units.mk0 x hx0 / Units.mk0 y hy0 with hu
  have huv : (u : k) = x / y := by simp [hu]
  have hu1 : valuation k (u : k) = 1 := by rw [huv, map_div₀, hx, hy, div_one]
  have hsub : (u : k) - 1 = (x - y) / y := by rw [huv]; field_simp
  have hle : valuation k ((u : k) - 1) ≤ valuation k (x - y) := by
    rw [hsub, map_div₀, hy, div_one]
  have hχu : χ u = 1 := h u hu1 hle
  have hxe : Units.mk0 x hx0 = u * Units.mk0 y hy0 := by rw [hu]; simp
  rw [ev_of_val χ _ hx, ev_of_val χ _ hy, hxe, map_mul, hχu, one_mul]
end GlobalTheory.PsType
