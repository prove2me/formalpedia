-- Prove2me | Theorems.hex_24.hex_5c.Thm_V7_Stage5AboveTwoLower_S5ARepair_stable_minimizers_of_uniform_interior_margin
-- name    : V7.Stage5AboveTwoLower.S5ARepair.stable_minimizers_of_uniform_interior_margin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:06:54.94787+00:00
-- url     : https://prove2.me/theorems/245cb99f-99ed-490e-acad-29cf2e5dbd40
-- title:
--   S5 ARepair: stable minimizers of uniform interior margin
-- statement:
--   A uniform interior margin is sufficient for the nearby-centre stability
--   hypothesis above. This isolates the remaining compactness task: produce one
--   positive `eta` that works for every minimizer in a neighbourhood.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/InfimalLocality.lean#L112-L136
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/InfimalLocality.lean#L112-L136

import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.stable_minimizers_of_uniform_interior_margin
    (kernel : SmoothingKernelData p d) {chi eta : ℝ}
    {ell₁ ell₂ : Point d → ℝ} {x : Point d}
    (hp : 1 ≤ p) (_heta : 0 < eta)
    (hnear : ∀ᶠ y in nhds x, lpNorm p (y - x) < eta)
    (hmargin : ∀ᶠ y in nhds x, ∃ v₁ v₂ : Point d,
      IsInfimalMinimizer kernel chi ell₁ y v₁ ∧
      IsInfimalMinimizer kernel chi ell₂ y v₂ ∧
      lpNorm p v₁ ≤ chi - eta ∧ lpNorm p v₂ ≤ chi - eta) :
    ∀ᶠ y in nhds x, ∃ v₁ v₂ : Point d,
      IsInfimalMinimizer kernel chi ell₁ y v₁ ∧
      IsInfimalMinimizer kernel chi ell₂ y v₂ ∧
      lpNorm p (y + v₁ - x) ≤ chi ∧
      lpNorm p (y + v₂ - x) ≤ chi := by sorry
