-- Prove2me | Theorems.hex_2c.hex_94.Thm_SMACDiscovery_p011_convexHeptagonAmong33
-- name    : SMACDiscovery.p011_convexHeptagonAmong33
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:51:16.618308+00:00
-- url     : https://prove2.me/theorems/2c94a6c9-63a0-5b85-8b78-cb01b35760eb
-- title:
--   SMAC 011　Erdős–Szekeres問題
-- statement:
--   どの3点も共線でない平面上の33点のうち、凸位置にある7点が必ず存在する。内部の空性は仮定しない。
-- source:
--   SMAC数学探索計画、2026-12-02、第1節 No.11。 https://prove2.me/my-missions/48c52541-325a-412c-8810-78f2e2097c15

import Mathlib

namespace SMACDiscovery

theorem p011_convexHeptagonAmong33 :
  ∀ p : Fin 33 → ℝ × ℝ, Function.Injective p →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ((p j).1 - (p i).1) * ((p k).2 - (p i).2) ≠
      ((p j).2 - (p i).2) * ((p k).1 - (p i).1)) →
    ∃ f : Fin 7 ↪ Fin 33, ConvexIndependent ℝ (p ∘ f) := by sorry

end SMACDiscovery
