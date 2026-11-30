-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_isHomog_pr_f85c33c676f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:42:11.111668+00:00
-- url     : https://prove2.me/submissions/7350ebaa-1253-46b6-b4d9-27d4ad2d1800

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_4f.hex_6b.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_3917f1320904
import Theorems.hex_3a.hex_71.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (q : Ideal A) : IsHomogIdeal (pr c t q) := fun _ hg d =>
  (mem_pr_homog (homogeneousComponent_isHomogeneous d _)).2 (mem_pr.1 hg d)
end ChowFormHeightComparison₂.CF.A
