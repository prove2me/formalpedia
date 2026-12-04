-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.sumW_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:56:21.002583+00:00
-- url     : https://prove2.me/submissions/4352dd85-9b7e-4888-ac1a-e529a463868e

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
variable {D : D7}
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution (k : Fin 2) (g : GL (Fin D.R.r) (ZMod (D.host.g k))) :
    ∑ c : Fin D.R.r → ZMod (D.host.g k), (D.ntypes.eSer k (Formalism.CyclotomicNorms.monicOf c)).coeff g =
      (1 : MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g k)))).coeff g := by
  rw [← Formalism.L2.SG.AllRowsOf.sum_eSer' k, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
end Formalism.L2.SG.Pf.AllRowsPCount
