-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.hl_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:48.137241+00:00
-- url     : https://prove2.me/submissions/92179163-3975-4f1c-80dd-1f8fc465ac66

import Mathlib
import Definitions.hex_8f.hex_f9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_HeqOfEqCast
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
import Definitions.hex_58.hex_33.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupLZeroRight
import Theorems.hex_8a.hex_13.Thm_CrystallineSemistableComparison_AdicCoh_unitQ
import Theorems.hex_fc.hex_2e.Thm_CrystallineSemistableComparison_AdicCoh_neZero_pow
import Theorems.hex_8a.hex_ac.Thm_CrystallineSemistableComparison_AdicCoh_vanish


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]
variable (hI : ZIn) {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of (PadicAlgCl l))) [IsProper p]
include hI p
variable [IsIntegral Y] (d : ℕ) [SmoothOfRelativeDimension d p]
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (n : ℤ) (hn : 2 * (d : ℤ) < n) : Subsingleton (Hl l (sch.obj Y) n 0) := by
  refine ⟨fun x y => Subtype.ext (funext fun k => ?_)⟩
  have := neZero_pow l k
  exact (vanish p d (l ^ k) (unitQ l k) hI n hn).elim _ _
end CrystallineSemistableComparison.AdicCoh
