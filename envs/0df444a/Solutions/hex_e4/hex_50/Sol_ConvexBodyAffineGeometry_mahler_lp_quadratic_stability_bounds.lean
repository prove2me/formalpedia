-- Prove2me | solution 1 for ConvexBodyAffineGeometry.mahler_lp_quadratic_stability_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:46:33.488652+00:00
-- url     : https://prove2.me/submissions/2f5bcaba-1ff2-4a1a-bcbc-68f6bd5be0ed

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution
    (cLo cHi : Int) (qs : List (Int × Int))
    (hqs : ∀ q ∈ qs, 0 ≤ q.1 ∧ cLo ≤ q.2 ∧ q.2 ≤ cHi) :
    cLo * wsum qs (fun _ => 1) ≤ wsum qs (fun q => q.2) ∧
    wsum qs (fun q => q.2) ≤ cHi * wsum qs (fun _ => 1) := by
  induction qs with
  | nil => simp [wsum]
  | cons hd tl ih =>
    simp only [wsum]
    have hhd := hqs hd (List.mem_cons_self ..)
    have htl := ih (fun q hq => hqs q (List.mem_cons_of_mem hd hq))
    have hlo := Int.mul_le_mul_of_nonneg_left hhd.2.1 hhd.1
    have hhi := Int.mul_le_mul_of_nonneg_left hhd.2.2 hhd.1
    have h1 : cLo * (hd.1 * 1 + wsum tl (fun _ => 1))
                = hd.1 * cLo + cLo * wsum tl (fun _ => 1) := by grind
    have h2 : cHi * (hd.1 * 1 + wsum tl (fun _ => 1))
                = hd.1 * cHi + cHi * wsum tl (fun _ => 1) := by grind
    exact ⟨by omega, by omega⟩
