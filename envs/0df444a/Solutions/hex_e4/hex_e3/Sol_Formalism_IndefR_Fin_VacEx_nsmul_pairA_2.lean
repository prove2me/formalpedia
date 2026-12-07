-- Prove2me | solution 2 for Formalism.IndefR.Fin.VacEx.nsmul_pairA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:49:13.079661+00:00
-- url     : https://prove2.me/submissions/4e0cda17-ba17-4d62-a4e9-3d343258ea6a

import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_13.hex_a0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExApp
import Theorems.hex_61.hex_72.Thm_P2M_Formalism_IndefR_Fin_VacEx_AF_ext__67293c95d818

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC Formalism.IndefR.Eqv
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution (N : ℕ) (a : Af D.host.F) : N • pairA D.host.F 0 a = pairA D.host.F 0 (N • a) := by
  refine AF_ext' ?_ ?_
  · rw [map_nsmul]; show N • (0 : Ainf D.host.F) = 0; exact nsmul_zero N
  · rw [map_nsmul]; rfl
end Formalism.IndefR.Fin.VacEx
