-- Prove2me | solution 1 for GlobalTheory.PsType.ev_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:45.773945+00:00
-- url     : https://prove2.me/submissions/d393b604-3100-4e4f-8ada-da433bc297d3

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
theorem _root_.solution (χ : kˣ →* ℂˣ) (x y : k) (hx : valuation k x = 1) (hy : valuation k y = 1) :
    ev χ (x * y) = ev χ x * ev χ y := by
  have hxy : valuation k (x * y) = 1 := by simp [hx, hy]
  rw [ev_of_val χ _ hxy, ev_of_val χ _ hx, ev_of_val χ _ hy, ← Units.val_mul, ← map_mul]
  congr 3
  ext
  simp
end GlobalTheory.PsType
