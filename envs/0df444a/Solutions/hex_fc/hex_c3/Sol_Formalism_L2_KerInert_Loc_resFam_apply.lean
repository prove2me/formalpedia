-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.resFam_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:16:43.566559+00:00
-- url     : https://prove2.me/submissions/2aad809c-7cb1-452c-a05b-4141adfe6d59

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
theorem _root_.solution {f : κ → ι} (hf : Function.Injective f) (k : κ) :
    resFam (R := R) f (f k) = MvPowerSeries.X k := by
  have h : ∃ k', f k' = f k := ⟨k, rfl⟩
  unfold resFam
  rw [dif_pos h, hf h.choose_spec]
end Formalism.L2.KerInert.Loc
