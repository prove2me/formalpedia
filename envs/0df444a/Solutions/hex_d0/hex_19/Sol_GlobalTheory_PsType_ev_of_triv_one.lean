-- Prove2me | solution 1 for GlobalTheory.PsType.ev_of_triv_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:49.712067+00:00
-- url     : https://prove2.me/submissions/c7e69e09-21db-48e1-801e-a7f2ed7010cb

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
import Theorems.hex_7e.hex_95.Thm_GlobalTheory_PsType_ev_of_val
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution (χ : kˣ →* ℂˣ) (x : k) (h : Triv χ 1) : ev χ x = 1 := by
  by_cases hx : valuation k x = 1
  · rw [ev_of_val χ _ hx]
    have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
    have hle : valuation k ((Units.mk0 x hx0 : k) - 1) ≤ valuation k (1 : k) := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> simp [hx]
    rw [h _ (by simpa using hx) hle]
    simp
  · simp [ev, hx]
end GlobalTheory.PsType
