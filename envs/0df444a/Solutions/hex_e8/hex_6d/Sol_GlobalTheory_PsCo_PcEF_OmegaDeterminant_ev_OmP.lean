-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.OmegaDeterminant.ev_OmP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:29:17.903479+00:00
-- url     : https://prove2.me/submissions/fa6edafe-22f1-4ce3-89c4-79fbd7c89002

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_93.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModeMatrixDetEqAdjointDet
import Theorems.hex_cd.hex_d0.Thm_GlobalTheory_PsCo_PcEF_OmegaDeterminant_ev_X_inr
import Theorems.hex_09.hex_69.Thm_GlobalTheory_PsCo_PcEF_OmegaDeterminant_OmP_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev OmP Mode dM dZ barM sg)
open ReciprocityTheory.ChartRestriction.DS.TRGap (physDet IsPhys)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.OmegaDeterminant
variable {n : ℕ}
namespace GlobalTheory.PsCo.PcEF.OmegaDeterminant
theorem _root_.solution (ε : Fin n → Bool) (k : Mat n) (x y : Mode ε) :
    ev k (OmP ε x y) = (if x.1.2 = y.1.2 then star (k y.1.1 x.1.1) else 0) -
      (if x.1.1 = y.1.1 then star (k x.1.2 y.1.2) else 0) := by
  rw [OmP_apply, map_sub, apply_ite (ev k), apply_ite (ev k), ev_X_inr, ev_X_inr, map_zero]
end GlobalTheory.PsCo.PcEF.OmegaDeterminant
