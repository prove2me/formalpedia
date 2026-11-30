-- Prove2me | solution 1 for GlobalTheory.HWL.conv_iff_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:09:22.072224+00:00
-- url     : https://prove2.me/submissions/acedf776-7510-4614-8c93-5bde1c98491a

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Theorems.hex_b9.hex_a7.Thm_GlobalTheory_HWL_Disc_sc_of_tendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries Filter Disc
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
namespace GlobalTheory.HWL
theorem _root_.solution (a : PowerSeries ↥LL.1) : Conv a ↔ SC a :=
  ⟨fun h => sc_of_tendsto h, fun h r h0 h1 => (h r h0 h1).tendsto_atTop_zero⟩
end GlobalTheory.HWL
