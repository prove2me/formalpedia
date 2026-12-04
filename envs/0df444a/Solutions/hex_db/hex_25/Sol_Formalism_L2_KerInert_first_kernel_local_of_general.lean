-- Prove2me | solution 1 for Formalism.L2.KerInert.first_kernel_local_of_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:49:19.660245+00:00
-- url     : https://prove2.me/submissions/eb673c0a-18ad-4e8e-91a6-444ed0cf943f

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_60.hex_54.Thm_Formalism_L2_KerInert_Loc_K1gen_resV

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
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.Loc Formalism.L2.G.Pend
namespace Formalism.L2.KerInert
theorem _root_.solution : FirstKernelLocalOfGeneral := by
  intro p _ X _ E hfin be T pos F H v j hj L0 hL0 La' hL' φ
  let _ := wittFractionAlgebraCp p
  exact K1gen_resV (g := fun e => (⟨v, e⟩ : X.EA j)) (fun a b h => eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    (H j hj L0 hL0 La' hL' φ)
end Formalism.L2.KerInert
