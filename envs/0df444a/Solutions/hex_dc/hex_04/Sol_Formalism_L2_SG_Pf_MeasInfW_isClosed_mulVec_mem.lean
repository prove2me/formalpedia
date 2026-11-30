-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.isClosed_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:40:23.522369+00:00
-- url     : https://prove2.me/submissions/a9b3d856-36bd-440a-a29a-9d397bccc473

import Mathlib
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
import Definitions.hex_7a.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_Closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution {n : ℕ} (x : Fin n → ℂ) (W : Submodule ℂ (Fin n → ℂ)) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℂ | (M - 1) *ᵥ x ∈ W} := by
  have hW : IsClosed (W : Set (Fin n → ℂ)) := W.closed_of_finiteDimensional
  exact hW.preimage ((continuous_id.sub continuous_const).matrix_mulVec continuous_const)
end Formalism.L2.SG.Pf.MeasInfW
