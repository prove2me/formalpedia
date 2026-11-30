-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.capS_univ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:12.953853+00:00
-- url     : https://prove2.me/submissions/08305c65-1af6-48a5-8608-c79bbd23793e

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs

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
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → ObjectProperty C) (S : Finset ι) :
    capS U Finset.univ ≤ capS U S :=
  fun _ hT α _ => hT α (Finset.mem_univ α)
end CrystallineSemistableComparison.Pb
