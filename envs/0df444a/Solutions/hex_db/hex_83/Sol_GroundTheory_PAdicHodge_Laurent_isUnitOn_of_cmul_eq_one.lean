-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.isUnitOn_of_cmul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:19.517998+00:00
-- url     : https://prove2.me/submissions/cc8cef9a-055d-4185-9a90-526867b3c550

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {r s : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hr : 0 < r) (hrs : r ≤ s) (ha : ∀ ρ ∈ Set.Icc r s, ConvergesAt a ρ)
    (hb : ∀ ρ ∈ Set.Icc r s, ConvergesAt b ρ) (hab : cmul a b = Pi.single 0 1) :
    IsUnitOn a r s ∧ IsUnitOn b r s := by
  haveI : Fact (∃ ρ ∈ Set.Icc r s, 0 < ρ) := ⟨⟨r, ⟨le_rfl, hrs⟩, hr⟩⟩
  have e : (⟨a, fun ρ hρ _ => ha ρ hρ⟩ : AnnulusRing K (Set.Icc r s)) * ⟨b, fun ρ hρ _ => hb ρ hρ⟩ = 1 :=
    AnnulusRing.ext hab
  exact ⟨(isUnitOn_iff hr _).2 ⟨⟨_, _, e, by rw [mul_comm]; exact e⟩, rfl⟩,
    (isUnitOn_iff hr _).2 ⟨⟨_, _, by rw [mul_comm]; exact e, e⟩, rfl⟩⟩
end GroundTheory.PAdicHodge.Laurent
