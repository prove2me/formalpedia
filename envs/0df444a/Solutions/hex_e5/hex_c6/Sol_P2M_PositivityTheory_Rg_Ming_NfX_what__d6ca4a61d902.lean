-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Ming_NfX_what__d6ca4a61d902
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:33:12.204852+00:00
-- url     : https://prove2.me/submissions/19f0a300-ee50-4e65-9ec8-80e56c5fc0fc

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_11.hex_2d.Thm_PositivityTheory_Rg_Ming_NfX_E_mul
import Theorems.hex_42.hex_41.Thm_PositivityTheory_Rg_Ming_NfX_rank_E
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {k : Type*} [Field k] {n r j : ℕ} (hj : j ≤ n) (y : Matrix (Fin n) (Fin r) k) (hy : y.rank ≤ j)
    (hc : LinearMap.range (E k n n j).mulVecLin ≤ LinearMap.range y.mulVecLin) : E k n n j * y = y := by
  classical
  have hE : (E k n n j).rank = j := rank_E hj
  have heq : LinearMap.range (E k n n j).mulVecLin = LinearMap.range y.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le hc
    exact (hy.trans hE.ge : y.rank ≤ (E k n n j).rank)
  have hEE : E k n n j * E k n n j = E k n n j := E_mul hj
  ext i l
  have hcol : y.mulVecLin (Pi.single l 1) ∈ LinearMap.range (E k n n j).mulVecLin := by
    rw [heq]
    exact LinearMap.mem_range_self _ _
  obtain ⟨v, hv⟩ := hcol
  have hv' : (E k n n j).mulVec v = y.mulVec (Pi.single l 1) := hv
  have key : (E k n n j * y).mulVec (Pi.single l 1) = y.mulVec (Pi.single l 1) := by
    rw [← Matrix.mulVec_mulVec, ← hv', Matrix.mulVec_mulVec, hEE]
  have := congrFun key i
  simpa [Matrix.mulVec_single_one] using this
end PositivityTheory.Rg.Ming.NfX
