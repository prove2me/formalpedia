-- Prove2me | solution 1 for MassDataIdxStIm.pe_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:13.12095+00:00
-- url     : https://prove2.me/submissions/0a15da19-884b-431b-a878-8f2f771d7e3e

import Definitions.hex_6f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags
import Definitions.hex_86.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSpanSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni)
variable {K : Type} [Field K] {r k : ℕ}
namespace MassDataIdxStIm
theorem _root_.solution (i : Fin r) : pe (k := k) (Fin.castSucc i) = Sum.inl i := by
  have h : ((Fin.castSucc i : Fin (r + 1)) : ℕ) < r := i.isLt
  unfold pe
  rw [dif_pos h]
  rfl
end MassDataIdxStIm
