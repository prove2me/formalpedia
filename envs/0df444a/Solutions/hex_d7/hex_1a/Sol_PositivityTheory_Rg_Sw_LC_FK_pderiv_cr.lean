-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.FK.pderiv_cr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T11:52:59.239027+00:00
-- url     : https://prove2.me/submissions/d815973c-2aff-428f-bd89-f08ec3bc8cee

import Definitions.hex_21.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_NullStableAlt
import Definitions.hex_62.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PderivComm
import Theorems.hex_78.hex_d8.Thm_PositivityTheory_Rg_Sw_LC_FK_sw_inj
import Theorems.hex_79.hex_cc.Thm_PositivityTheory_Rg_Sw_LC_FK_pderiv_comm
import Theorems.hex_88.hex_37.Thm_PositivityTheory_Rg_Sw_LC_FK_cr_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.FK
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.LC.FK
theorem _root_.solution (c : ℝ) (k k' : Fin m × Fin n × Bool) (Q : PX m n) :
    pderiv (sw k') (cr c k Q) = cr c k (pderiv (sw k') Q) + (if k = k' then (2 * c : ℂ) else 0) • Q := by
  classical
  rw [cr_apply, cr_apply, map_add, map_neg, Derivation.map_smul, pderiv_mul, pderiv_X, pderiv_comm (sw k') k]
  by_cases h : k = k'
  · subst h; simp; ring
  · have : sw k' ≠ sw k := fun e => h (sw_inj.1 e).symm
    simp [h, this]
end PositivityTheory.Rg.Sw.LC.FK
