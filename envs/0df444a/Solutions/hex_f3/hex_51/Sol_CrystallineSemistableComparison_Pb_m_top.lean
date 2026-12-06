-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.m_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:45:33.167304+00:00
-- url     : https://prove2.me/submissions/961963de-59c2-436a-8673-5d684d209a25

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Theorems.hex_ba.hex_8a.Thm_CrystallineSemistableComparison_Pb_sm_proper_q
import Theorems.hex_87.hex_a8.Thm_CrystallineSemistableComparison_Pb_k_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (M : Model l K) (h : M.Sm) (d : ℕ) (hd : M.Conn d) (j : ℕ) : ∀ x ∈ FilR M.q j (d + 1), x = 0 :=
  have := sm_proper_q h
  have := hd.2
  k_top M.q d j
end CrystallineSemistableComparison.Pb
