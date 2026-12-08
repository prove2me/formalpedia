-- Prove2me | Theorems.hex_41.hex_ab.Thm_FiniteEnergyPlane_diskJet1_add_smul
-- name    : FiniteEnergyPlane.diskJet1_add_smul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T17:59:38.928877+00:00
-- url     : https://prove2.me/theorems/41ab6efc-57ed-59d2-b692-fa480a114ac8
-- title:
--   The L^4 1-jet is linear on maps smooth on the closed disk
-- statement:
--   For maps $f,g:\mathbb C\to V_1=\mathbb R^4$ smooth on the closed unit disk and real numbers $a,b$, the $L^4$ 1-jet satisfies
--   $$\mathrm{jet}_1(af+bg)=a\,\mathrm{jet}_1 f+b\,\mathrm{jet}_1 g,$$
--   where $\mathrm{jet}_1 g=(g,Dg)$ is taken as a pair of $L^4$ classes on the open unit disk (`diskJet1`).
--
--   Role: makes the 1-jets of smooth maps a linear subspace of the jet space, so that `diskW1p` is the closure of that set itself (Hofer's local disk family, Thm 17).
--
--   Formalization note: `diskJet1` sends a map that is not in $L^4$ to $0$ componentwise; smoothness on the closed disk rules this case out.
-- source:
--   Standard; cf. H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Section 4

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The `L⁴` 1-jet is linear on maps smooth on the closed unit disk. -/
theorem diskJet1_add_smul (f g : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hg : ContDiffOn ℝ ∞ g (closedBall 0 1)) (a b : ℝ) :
    diskJet1 (a • f + b • g) = a • diskJet1 f + b • diskJet1 g := by
  sorry

end FiniteEnergyPlane
