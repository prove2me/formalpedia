-- Prove2me | Theorems.hex_11.hex_73.Thm_Prove2MeCircularUpperHalfCirculants_denominator_four
-- name    : Prove2MeCircularUpperHalfCirculants.denominator_four
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:51:08.886943+00:00
-- url     : https://prove2.me/theorems/11730fd8-beae-5707-b02f-b3bc80bc2364
-- title:
--   The 18-connected circulant of index 75/4
-- statement:
--   The circulant on Z/25Z with lengths 1, 2, 3 and 7 through 12 is 18-regular and connected after deletion of fewer than 18 vertices. Its circular index is 75/4. [Original source](https://arxiv.org/html/2603.08822v1#S8) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-circulants/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-circulants/FORMALIZATION.md)
-- source:
--   Mazák and Zrubák, Section 8, Problems 6 and 7, denominators three and four, https://arxiv.org/html/2603.08822v1#S8

import Definitions.hex_58.hex_97.Def_Prove2MeCircularUpperHalfCirculants

open Prove2MeCircularUpperHalfCirculants

open scoped BigOperators

theorem Prove2MeCircularUpperHalfCirculants.denominator_four :
    let G := Cayley 25 (fun s => (1 ≤ s ∧ s ≤ 3) ∨ (7 ≤ s ∧ s ≤ 12))
    Regular G 18 ∧ Resilient G 18 ∧ circleIndex G = (75 : ℝ)/4 := by sorry
