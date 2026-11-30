-- Prove2me | solution 1 for Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces.coe_self_dual_lattice_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:35:27.062909+00:00
-- url     : https://prove2.me/submissions/c2d83ed3-6503-4a12-8dbb-78d268ce9448

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_24.hex_37.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SelfDualLatticeIsSelfDual
import Theorems.hex_6e.hex_53.Thm_Formalism_IndefR_Fin_SelfDualLatticeFinitePlaces_mem_self_dual_lattice_set

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces
theorem _root_.solution (V : HSp D) : (l0s V : Set (Fin V.rank → D.host.E)) = L0c D V := by
  ext x; exact mem_self_dual_lattice_set V x
end Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces
