-- Prove2me | Theorems.hex_07.hex_29.Thm_CatalanHashing_Dynamic_fsch_ps_stretch
-- name    : CatalanHashing.Dynamic.fsch_ps_stretch
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T17:17:36.492043+00:00
-- url     : https://prove2.me/theorems/07293056-249c-58db-9747-77e56a35d5c0
-- title:
--   Theorem 7.4 — processor-sharing stretch for the finite circular hash-table queue
-- statement:
--   Under independent uniform circular arrivals, fixed positive service requirements and load at most $1-\varepsilon$, the expected sojourn of job $x$ is at most $|x|/\varepsilon$. For a nonempty set of $n$ jobs, the expected maximum of the realized sojourn-to-size ratios is at most $(\ln n+1)/\varepsilon$. Sojourn is measured by the sum of virtual service interval overlaps.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §7 and Appendix B. https://arxiv.org/html/2611.05235v1#S7.SS4

import Definitions.hex_74.hex_70.Def_CatalanHashing_Dynamic_VirtualIntervals

open MeasureTheory
open scoped ENNReal Classical

namespace CatalanHashing.Dynamic

theorem fsch_ps_stretch (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) [NeZero m]
    {ι : Type*} [Fintype ι] [Nonempty ι] (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (hload : (∑ x, (len x : ℝ)) ≤ (1 - ε) * m) :
    (∀ x : ι, (∫⁻ h : ι → unitInterval, FairSojourn.sojourn m len h x
        ∂(Measure.pi fun _ => volume)) ≤ ENNReal.ofReal ((len x : ℝ) / ε)) ∧
    (∫⁻ h : ι → unitInterval, (Finset.univ : Finset ι).sup (fun x =>
        FairSojourn.sojourn m len h x / (len x : ℝ≥0∞))
        ∂(Measure.pi fun _ => volume)) ≤
      ENNReal.ofReal ((Real.log (Fintype.card ι : ℝ) + 1) / ε) := by sorry

end CatalanHashing.Dynamic
