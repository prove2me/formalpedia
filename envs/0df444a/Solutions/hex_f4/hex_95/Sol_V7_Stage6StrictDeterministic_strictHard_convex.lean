-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.strictHard_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:12.961096+00:00
-- url     : https://prove2.me/submissions/feae8e16-f839-46fd-8353-94e71d288618

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Theorems.hex_e8.hex_16.Thm_V7_Stage6StrictDeterministic_strictHardFamily_eq_hardValue
import Theorems.hex_2b.hex_04.Thm_V7_Stage6StrictDeterministic_hardValue_convex


set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (x0 : StrictPoint)
    (heps : 0 < eps) (hH : 0 < H) :
    O3.IsConvexObjective (strictHardFamily eps x0 H) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hs := (hardValue_convex heps hH).2
      (Set.mem_univ (x 0 - x0 0)) (Set.mem_univ (y 0 - x0 0)) ha hb hab
  change hardValue eps H (a * (x 0 - x0 0) + b * (y 0 - x0 0)) ≤
    a * hardValue eps H (x 0 - x0 0) + b * hardValue eps H (y 0 - x0 0) at hs
  rw [strictHardFamily_eq_hardValue, strictHardFamily_eq_hardValue,
    strictHardFamily_eq_hardValue]
  change hardValue eps H (a * x 0 + b * y 0 - x0 0) ≤
    a * hardValue eps H (x 0 - x0 0) + b * hardValue eps H (y 0 - x0 0)
  have harg : a * x 0 + b * y 0 - x0 0 =
      a * (x 0 - x0 0) + b * (y 0 - x0 0) := by
    linear_combination (x0 0) * hab
  rw [harg]
  exact hs
end V7.Stage6StrictDeterministic
