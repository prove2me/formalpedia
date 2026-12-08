-- Prove2me | Theorems.hex_3e.hex_bc.Thm_Prove2MeSevenCoordinateCriticalPlane_large_speed_consequence
-- name    : Prove2MeSevenCoordinateCriticalPlane.large_speed_consequence
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:45:00.65193+00:00
-- url     : https://prove2.me/theorems/3ebc7219-d974-5081-bf39-9263f3183cbe
-- title:
--   Exact shape and value above the proved Euclidean cutoff
-- statement:
--   Every primitive tuple of seven positive integer speeds with Euclidean norm at least 7·42¹⁰ and loneliness below one seventh consists of 1 through 6 followed by 7s for some positive integer s, and its loneliness equals s/(7s+1). [Original source](https://arxiv.org/html/2610.40694v1#S11) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-six-speeds/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-six-speeds/README.md)
-- source:
--   Yi, Gill and Bu, Lonely Runner results, Lemma 11.2 and Theorem 11.1(iii); classification of the seven-coordinate critical planes, https://arxiv.org/html/2610.40694v1#S11

import Definitions.hex_13.hex_ec.Def_Prove2MeSevenCoordinateCriticalPlane

open Prove2MeSevenCoordinateCriticalPlane

open scoped BigOperators

theorem Prove2MeSevenCoordinateCriticalPlane.large_speed_consequence (D : List ℕ) (_hD : Primitive 7 D)
    (_hnorm : 7*(42:ℝ)^10 ≤ Real.sqrt (∑ d ∈ D.toFinset, (d : ℝ)^2))
    (_hnear : NearTight 7 D) :
    ∃ s : ℕ, 0<s ∧ D.Perm (cliqueFamily 7 s) ∧
      loneliness D=(s : ℝ)/(7*(s : ℝ)+1) := by sorry
