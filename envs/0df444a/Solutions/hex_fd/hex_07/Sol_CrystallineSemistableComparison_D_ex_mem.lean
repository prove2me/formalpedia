-- Prove2me | solution 1 for CrystallineSemistableComparison.D.ex_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:31.220895+00:00
-- url     : https://prove2.me/submissions/e82d73db-7b6e-4676-8732-74f6414422fc

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded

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
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (h : RGr l) (A : PAlg l) (n r : ℕ) (y : (FilF l n r).obj A) (x : A.W)
    (hx : fv y - A.toAcr n x * A.dxi n r ∈ A.Fil n (r + 1)) (h0 : (Ideal.Quotient.mk (Ideal.span {(l : A.U) ^ n}) (A.th x) : A.Un n) = 0) :
    fv y ∈ A.Fil n (r + 1) := by
  have hm := ((h A n r).2 x).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have : fv y = (fv y - A.toAcr n x * A.dxi n r) + A.toAcr n x * A.dxi n r := by ring
  rw [this]; exact add_mem hx hm
end CrystallineSemistableComparison.D
