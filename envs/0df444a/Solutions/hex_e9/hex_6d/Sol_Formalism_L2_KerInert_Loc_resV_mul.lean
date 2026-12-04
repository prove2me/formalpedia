-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.resV_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:52:25.666937+00:00
-- url     : https://prove2.me/submissions/899bb5f2-2842-404f-b993-59b39c59d313

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_c8.hex_2a.Thm_Formalism_L2_KerInert_Loc_hasSubst_resFam
import Theorems.hex_8f.hex_bb.Thm_Formalism_L2_KerInert_Loc_resV_eq_subst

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
theorem _root_.solution [Finite ι] {f : κ → ι} (hf : Function.Injective f) (a b : MvPowerSeries ι R) :
    resV f (a * b) = resV f a * resV f b := by
  rw [resV_eq_subst hf, resV_eq_subst hf a, resV_eq_subst hf b, MvPowerSeries.subst_mul (hasSubst_resFam f)]
end Formalism.L2.KerInert.Loc
