-- Prove2me | Theorems.hex_0b.hex_be.Thm_Airr_8Q9A9K_edddagger_family_V_integrality_and_invariants
-- name    : Airr_8Q9A9K.edddagger_family_V_integrality_and_invariants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:20:54.477881+00:00
-- url     : https://prove2.me/theorems/0bbe671a-d3d2-5cfc-bf20-a99b3a0b9f2e
-- title:
--   Edddagger family V integrality and invariants: Theorem 10: Global minimal SEMISTABLE Level-6 Frey curve E^ddagger_{x,y} (Family V: 6|z, p>=7):
-- statement:
--   Theorem 10: Global minimal SEMISTABLE Level-6 Frey curve E^ddagger_{x,y} (Family V: 6|z, p>=7):
--       Integrality of a4 = (x+1)/48 and a6 = (3*x + 2*y^2 + 1)/1728 and exact invariants
--       c4 = -x, c6 = -y^2, 1728 * Delta = -(x^3 + y^4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8Q9A9K.edddagger_family_V_integrality_and_invariants` from `lean/BealLevel3Collapse.lean` (`ARR-2026-1Y5Y150A8M8Q9A9K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes", AIRR.SCIENCE record ARR-2026-1Y5Y150A8M8Q9A9K, https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/ — lean/BealLevel3Collapse.lean#L735-L790

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem Airr_8Q9A9K.edddagger_family_V_integrality_and_invariants
    (x y z64 z27 : Int) (hy_odd : y % 2 = 1) (hy3 : ¬(3 ∣ y))
    (heq64 : x ^ 3 + y ^ 4 = 64 * z64) (heq27 : x ^ 3 + y ^ 4 = 27 * z27) :
    48 ∣ (x + 1) ∧ 1728 ∣ (3 * x + 2 * y ^ 2 + 1) ∧
    (∀ a4 a6 : Int, 48 * a4 = x + 1 → 1728 * a6 = 3 * x + 2 * y ^ 2 + 1 →
      let b2 := (1 : Int)
      let b4 := 2 * a4
      let b6 := 4 * a6
      let b8 := a6 - a4 ^ 2
      let c4 := b2 ^ 2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let Δ := -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
      c4 = -x ∧ c6 = -y ^ 2 ∧ 1728 * Δ = -(x ^ 3 + y ^ 4)) := by sorry
