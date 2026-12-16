-- Prove2me | Theorems.hex_2d.hex_07.Thm_OpenProblems_QEDM045Aux_wide_crossing
-- name    : OpenProblems.QEDM045Aux.wide_crossing
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T19:39:36.655696+00:00
-- url     : https://prove2.me/theorems/2d07240a-4a72-57ba-bf4a-57656147bd07
-- title:
--   Symmetric ABC flow: uniform crossing criterion from three samples
-- statement:
--   For the symmetric ABC flow, three sufficiently accurate samples at the nominal time imply a continuous crossing map on the entire starting rectangle under the explicit frame, velocity and error bounds of the statement. The samples are at the center and the center plus each of the two spanning vectors. The destination horizontal and vertical coordinates must fit the respective linear models 1.027u and 0.974v with coefficient error at most 0.008. The normal coordinate must fit zero with coefficient error at most 3 × 10⁻⁸. The map sends opposite horizontal faces to or beyond the respective destination faces, lands inside the destination rectangle whenever its horizontal coordinate is in range, and advances each starting point for a time within 10⁻⁷ of the nominal time.
-- source:
--   Explicit local calculation for OpenProblems.QEDM045.claim. Original reduction for QED-M045, https://floration.github.io/QED/#QED-M045. General local criterion for both candidate branches.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem wide_crossing (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ)
    (p0 inA inB ix dst b0 b1 mx b2 my mz p1 p2 y0 y1 y2 vel : R3) (h : ℝ)
    :
    let r : ℝ := 1/10^7
    let e : ℝ := 1/10^14
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let size := fun m : R3 => |m 0|+|m 1|+|m 2|
    let mix := fun (u v : ℝ) (p a b : R3) => p + u • (a-p) + v • (b-p)
    let rowTest := fun (m p a b d : R3) (s t δ : ℝ) =>
      |dot m (p-d)| + |dot m (a-p)-s| + |dot m (b-p)-t| ≤ δ
    let box := fun p a b : R3 => {x : R3 | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = p + u • a + v • b}
    (0 < h-r ∧ h+r < 0.251) →
    (‖Φ h p0 - y0‖ ≤ 11*e) →
    (‖Φ h p1 - y1‖ ≤ 11*e) →
    (‖Φ h p2 - y2‖ ≤ 11*e) →
    (‖abc (Φ h p0) - vel‖ ≤ 38*e) →
    (‖p1 - p0‖ ≤ 0.55*r) →
    (‖p2 - p0‖ ≤ 0.55*r) →
    (rowTest mx y0 y1 y2 dst 1.027 0 0.008 ∧ size mx ≤ 7000000000 ∧ |dot mx vel| ≤ 1) →
    (rowTest my y0 y1 y2 dst 0 0.974 0.008 ∧ size my ≤ 7000000000 ∧ |dot my vel| ≤ 1) →
    (rowTest mz y0 y1 y2 dst 0 0 (3/10^8) ∧ size mz ≤ 2 ∧ 0.37 ≤ dot mz vel) →
    (p1 - p0 = inA) →
    (p2 - p0 = inB) →
    (∀ u v : ℝ, dot ix (mix u v p0 p1 p2 - p0) = u) →
    (∀ x : R3, x = dot mx x • b0 + dot my x • b1 + dot mz x • b2) →
    ∃ F : R3 → R3, ContinuousOn F (box p0 inA inB) ∧
    ∀ x ∈ box p0 inA inB,
      (dot ix (x-p0) = -1 → dot mx (F x-dst) ≤ -1) ∧
      (dot ix (x-p0) = 1 → 1 ≤ dot mx (F x-dst)) ∧
      (|dot mx (F x-dst)| ≤ 1 → F x ∈ box dst b0 b1) ∧
      ∃ t ∈ Set.Icc (h-r) (h+r), Φ t x = F x := by
  sorry
end OpenProblems.QEDM045Aux
