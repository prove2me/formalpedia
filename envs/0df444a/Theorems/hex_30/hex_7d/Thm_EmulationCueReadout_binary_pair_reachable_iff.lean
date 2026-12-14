-- Prove2me | Theorems.hex_30.hex_7d.Thm_EmulationCueReadout_binary_pair_reachable_iff
-- name    : EmulationCueReadout.binary_pair_reachable_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T10:40:12.638225+00:00
-- url     : https://prove2.me/theorems/307de5af-ed49-5dd6-94bc-1de89efa11e6
-- title:
--   Exact joint response shifts for two bipolar cues with bounded shared weight changes
-- statement:
--   Two fixed cues have entries +1 for true and −1 for false. Each real weight change d_j may range anywhere in the closed interval [−c_j,c_j] with c_j≥0, and the same change vector drives both outputs. Let A sum the caps where the cues agree, and D sum the caps where they disagree. Prove that the two signed response changes s and t are simultaneously attainable exactly when |s+t| ≤ 2A and |s−t| ≤ 2D. The criterion includes coincident or opposite cues and zero-capacity groups.
-- source:
--   Finite two-cue exercise in the geometry of a box under a linear map. For the representation of such images as zonotopes see S. Sadraddini and R. Tedrake, Linear Encodings for Polytope Containment Problems (2019), Section II, https://arxiv.org/abs/1903.05214 . The two explicit inequalities here are for binary signed cues.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationCueReadout
theorem binary_pair_reachable_iff (n : Nat) (first second : Fin n → Bool)
    (cap : Fin n → ℝ) (hc : ∀ j, 0 ≤ cap j) (s t : ℝ) :
    let same := ∑ j ∈ Finset.univ.filter (fun j => first j = second j), cap j
    let diff := ∑ j ∈ Finset.univ.filter (fun j => first j ≠ second j), cap j
    (∃ change : Fin n → ℝ, (∀ j, |change j| ≤ cap j) ∧
      (∑ j, if first j = true then change j else -(change j)) = s ∧
      (∑ j, if second j = true then change j else -(change j)) = t) ↔
    |s + t| ≤ 2 * same ∧ |s - t| ≤ 2 * diff := by sorry
end EmulationCueReadout
