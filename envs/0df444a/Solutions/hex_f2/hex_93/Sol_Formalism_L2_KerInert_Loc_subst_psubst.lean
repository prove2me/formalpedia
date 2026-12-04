-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.subst_psubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:21.993654+00:00
-- url     : https://prove2.me/submissions/4f102c42-61a8-4b17-93e5-f2108b2abbd5

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT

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
theorem _root_.solution {σ τ : Type} {b : σ → MvPowerSeries τ R} (hb : MvPowerSeries.HasSubst b)
    {c : MvPowerSeries σ R} (hc : MvPowerSeries.constantCoeff c = 0) (L : PowerSeries R) :
    MvPowerSeries.subst b (PowerSeries.subst c L) = PowerSeries.subst (MvPowerSeries.subst b c) L := by
  have hc' : MvPowerSeries.HasSubst (fun _ : Unit => c) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hc)
  rw [PowerSeries.subst, PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply hc' hb]
end Formalism.L2.KerInert.Loc
