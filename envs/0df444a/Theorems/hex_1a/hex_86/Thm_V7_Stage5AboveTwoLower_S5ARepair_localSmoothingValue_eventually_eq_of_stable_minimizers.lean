-- Prove2me | Theorems.hex_1a.hex_86.Thm_V7_Stage5AboveTwoLower_S5ARepair_localSmoothingValue_eventually_eq_of_stable_minimizers
-- name    : V7.Stage5AboveTwoLower.S5ARepair.localSmoothingValue_eventually_eq_of_stable_minimizers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:06:43.993552+00:00
-- url     : https://prove2.me/theorems/1a86d873-14f9-41ed-b7e8-9a1e14cd65f4
-- title:
--   S5 ARepair: local Smoothing Value eventually eq of stable minimizers
-- statement:
--   The exact logical core of value locality. Once minimizers at nearby
--   centres stay inside the original closed smoothing ball, equality of the two
--   objectives on that ball forces equality of the two infimal values.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/InfimalLocality.lean#L72-L107
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/InfimalLocality.lean#L72-L107

import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.localSmoothingValue_eventually_eq_of_stable_minimizers
    (kernel : SmoothingKernelData p d) {chi : ℝ} {ell₁ ell₂ : Point d → ℝ}
    {x : Point d}
    (heq : ∀ u, lpNorm p u ≤ chi → ell₁ (x + u) = ell₂ (x + u))
    (hstable : ∀ᶠ y in nhds x, ∃ v₁ v₂ : Point d,
      IsInfimalMinimizer kernel chi ell₁ y v₁ ∧
      IsInfimalMinimizer kernel chi ell₂ y v₂ ∧
      lpNorm p (y + v₁ - x) ≤ chi ∧
      lpNorm p (y + v₂ - x) ≤ chi) :
    localSmoothingValue kernel chi ell₁ =ᶠ[nhds x]
      localSmoothingValue kernel chi ell₂ := by sorry
