-- Prove2me | Theorems.hex_28.hex_d7.Thm_P06_LargeFreshSlotOptimum
-- name    : P06_LargeFreshSlotOptimum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T18:29:16.344536+00:00
-- url     : https://prove2.me/theorems/28d75ba2-f76c-5897-8455-cad169a0158a
-- title:
--   Exact minimum slot count for at least three fresh variables
-- statement:
--   For a nonempty old-deficit profile, select an owner of largest deficit. Let D be the sum, d the largest deficit, and M=min(floor(D/2),D−d). There is a matching of M distinct-owner indexed old stubs. For the numerical exact-four slot architecture with F≥3 fresh variables, feasibility is exactly 2D−3M≤4F and F≡2D (mod 3). The least F is the first integer at least max(3,ceil((2D−3M)/4)) with that residue. This optimizes numerical slot schedules, not complete CNF constructions or the F=0,1,2 branches; no formula realizability or IPS preservation is claimed.
-- source:
--   Combines an independent elementary arithmetic characterization and minimum with the public sharp indexed old-stub matching theorem.

import Definitions.hex_04.hex_9f.Def_P06_LargeFreshOptimumModel

theorem P06_LargeFreshSlotOptimum (profile : List ℕ) (a : Fin profile.length)
    (hMax : ∀ i, profile.get i ≤ profile.get a) :
    let D := profile.sum
    let M := min (D / 2) (D - profile.get a)
    (∃ pair : Fin M → IndexedOldStub profile × IndexedOldStub profile,
      Function.Injective pair ∧ IndexedOldStubMatching pair) ∧
    (∀ F, LargeFreshSchedule D M F ↔
      3 ≤ F ∧ 2 * D - 3 * M ≤ 4 * F ∧ F % 3 = (2 * D) % 3) ∧
    LargeFreshSchedule D M (LargeFreshMinimum D M) ∧
    (∀ F, LargeFreshSchedule D M F → LargeFreshMinimum D M ≤ F) := by sorry
