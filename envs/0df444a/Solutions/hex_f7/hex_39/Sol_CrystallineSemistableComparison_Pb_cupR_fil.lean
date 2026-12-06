-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.cupR_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:36:19.84771+00:00
-- url     : https://prove2.me/submissions/3232bb36-9217-4fda-964c-1628f4781ae4

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Theorems.hex_ab.hex_ba.Thm_CrystallineSemistableComparison_Pb_cupR_eq
import Theorems.hex_a7.hex_75.Thm_CrystallineSemistableComparison_Pb_k_cup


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
theorem _root_.solution (M : Model l K) (i j r s : ℕ) : ∀ x ∈ FilR M.q i r, ∀ y ∈ FilR M.q j s, cupR M i j x y ∈ FilR M.q (i + j) (r + s) :=
  fun x hx y hy => cupR_eq M i j x y ▸ (k_cup M.q i j).2 r s x hx y hy
end CrystallineSemistableComparison.Pb
