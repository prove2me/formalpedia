-- Prove2me | Theorems.hex_17.hex_f6.Thm_MindUpload_ReferencePaths_exactSharedReferenceInflation
-- name    : MindUpload.ReferencePaths.exactSharedReferenceInflation
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T14:32:56.980748+00:00
-- url     : https://prove2.me/theorems/17f6aa60-203f-56ef-b6c2-593d7540a719
-- title:
--   Exact uncertainty inflation needed to reconcile EEG reference chains
-- statement:
--   HumanFlux records EEG reference and unit metadata before deriving features. Consider a synthetic calibration in which several independent reference chains estimate the same electrode-to-electrode voltage offset, in common units and at the same instant. Chain $i$ reports a signed offset $c_i$ and a nonnegative absolute error radius $r_i$. Each radius already accounts for the error model along that chain. A proposed common inflation $s\ge0$ changes the interval to $[c_i-sr_i,c_i+sr_i]$; zero-radius reports remain exact.
--
--   Prove that one offset $x$ is consistent with every inflated interval if and only if the centers of all zero-radius reports agree and
--   $$
--    s\;\ge\;\max\!\left(\{0\}\cup
--    \left\{\frac{|c_i-c_j|}{r_i+r_j}:\ r_i+r_j>0\right\}\right).
--   $$
--   In particular the nonnegative threshold is attained when the exact reports agree. If two zero-radius centers disagree, no finite inflation is enough. For example, reports centered at $0,4,7$ with radii $1,2,1$ require inflation at least $7/2$, and an offset of $7/2$ then satisfies all three.
--
--   This is a finite one-dimensional minimax consistency calculation. It treats only one common unknown offset and separate interval constraints, not simultaneous calibration of a general reference network. It does not diagnose which reference is wrong or guarantee a statistical coverage probability. EEG reference and unit metadata are discussed in Pernet et al., EEG-BIDS (2019), doi:10.1038/s41597-019-0104-8. The interval model is a synthetic extension, not a rule from EEG-BIDS. In the Lean expression division by zero evaluates to zero, and those pairs are checked separately.
-- source:
--   https://mind-upload.com/projects/resources/

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace MindUpload.ReferencePaths

theorem exactSharedReferenceInflation {ι : Type} (paths : Finset ι)
    (reading radius : ι → ℝ) (scale : ℝ) (hscale : 0 ≤ scale)
    (hr : ∀ i ∈ paths, 0 ≤ radius i) :
    let ratios := (paths ×ˢ paths).image
      (fun ij : ι × ι => |reading ij.1 - reading ij.2| / (radius ij.1 + radius ij.2))
    let candidates := insert (0 : ℝ) ratios
    let threshold := candidates.max' (Finset.insert_nonempty 0 ratios)
    (∃ x : ℝ, ∀ i ∈ paths, |x - reading i| ≤ scale * radius i) ↔
      (∀ i ∈ paths, ∀ j ∈ paths, radius i + radius j = 0 → reading i = reading j) ∧
      threshold ≤ scale := by sorry

end MindUpload.ReferencePaths
