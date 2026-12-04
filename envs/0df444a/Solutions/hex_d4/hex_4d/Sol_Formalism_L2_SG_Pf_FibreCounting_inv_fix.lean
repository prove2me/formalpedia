-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.inv_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:55:49.559422+00:00
-- url     : https://prove2.me/submissions/12c024c1-58d7-4d20-a95d-9496fa1bfc9e

import Mathlib
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {c : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hfix : ∀ a, c (F0.fvec a) = F0.fvec a) :
    ∀ a, c⁻¹ (F0.fvec a) = F0.fvec a := by
  intro a
  show c.symm (F0.fvec a) = F0.fvec a
  rw [LinearEquiv.symm_apply_eq, hfix]
end Formalism.L2.SG.Pf.FibreCounting
