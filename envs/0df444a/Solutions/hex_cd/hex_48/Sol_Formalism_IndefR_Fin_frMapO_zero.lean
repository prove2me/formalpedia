-- Prove2me | solution 1 for Formalism.IndefR.Fin.frMapO_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:51:54.388274+00:00
-- url     : https://prove2.me/submissions/cb6ec58f-2e5c-4958-9756-0ed1d99acb8a

import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Definitions.hex_62.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FrameInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
namespace Formalism.IndefR.Fin
theorem _root_.solution : frMapO S T βS βT 0 = 0 := by
  unfold frMapO
  rw [Matrix.map_zero (toEAf D) (toEAf D).map_zero, Matrix.mul_zero, Matrix.zero_mul]
end Formalism.IndefR.Fin
