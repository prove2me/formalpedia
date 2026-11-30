-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicGeo.proper_str
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:33:18.092857+00:00
-- url     : https://prove2.me/submissions/2d9ab002-6faa-43e7-93e3-7028ea9250e1

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Theorems.hex_5b.hex_59.Thm_CrystallineSemistableComparison_AdicGeo_proper_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicGeo
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.AdicGeo
theorem _root_.solution {M : Model l K} (h : M.Good) : IsProper (str M) := by
  have := proper_p h
  infer_instance
end CrystallineSemistableComparison.AdicGeo
