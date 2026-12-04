-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppIdx.yI_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:10:13.338974+00:00
-- url     : https://prove2.me/submissions/e7bd47c6-e0c6-44b0-95cf-d9ff319e0167

import Mathlib
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppIdx
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsKpp
variable {s kk r : ℕ}
namespace Formalism.L2.SG.Pf.KppIdx
theorem _root_.solution (hr : r = kk + 2 * s + 1) (a : Fin s) : (yI hr a).1 = s + kk + 1 + a.1 := rfl
end Formalism.L2.SG.Pf.KppIdx
