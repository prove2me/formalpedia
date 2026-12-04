-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmP.mem_coordL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:59:34.424478+00:00
-- url     : https://prove2.me/submissions/50c937bc-2dc5-4695-9641-3a66da3af8d9

import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Theorems.hex_fe.hex_d8.Thm_Formalism_IndefR_Seed_FrmP_coordMap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Seed.FrmP
theorem _root_.solution (V : HSp D) (x : Fin V.rank → D.host.E) : x ∈ coordL V ↔ x ∈ Formalism.MainNotions.StandardLattice.L0c D V := by
  show coordMap V x ∈ V.L0 ↔ _
  rw [coordMap_apply]
  rfl
end Formalism.IndefR.Seed.FrmP
