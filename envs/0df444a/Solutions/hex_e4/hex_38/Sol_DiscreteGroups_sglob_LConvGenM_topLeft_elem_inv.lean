-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenM.topLeft_elem_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:00:39.820041+00:00
-- url     : https://prove2.me/submissions/ae4c9f08-2111-4804-b74d-6390a37e66a5

import Definitions.hex_9f.hex_87.Def_Development_DiscreteGroups_GlobalIrreducibility_TopLeftXAInv
import Definitions.hex_e4.hex_bf.Def_Development_DiscreteGroups_GlobalIrreducibility_TopLeftElemInv
import Theorems.hex_e5.hex_a5.Thm_DiscreteGroups_sglob_LConvGenM_topLeft_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
variable (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) {p : Fin n} (hp : p.val < j) (hne : p ≠ i0 j hj hj1)
include hp
namespace DiscreteGroups.sglob.LConvGenM
theorem _root_.solution (y : k) :
    TopLeft j (((GlobalTheory.RootUp.elem hne y)⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  intro i l h
  show (1 - Matrix.single p (i0 j hj hj1) y) i l = _
  rw [Matrix.sub_apply, topLeft_single j hj hj1 hp y i l h, sub_zero]
end DiscreteGroups.sglob.LConvGenM
