-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.hasSubst_resFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:25:40.531477+00:00
-- url     : https://prove2.me/submissions/97ec0f1b-ed83-4240-a918-73d1488992f6

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_97.hex_93.Thm_Formalism_L2_KerInert_Loc_cc_resFam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution [Finite ι] (f : κ → ι) : MvPowerSeries.HasSubst (resFam (R := R) f) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (fun i => cc_resFam f i)
end Formalism.L2.KerInert.Loc
