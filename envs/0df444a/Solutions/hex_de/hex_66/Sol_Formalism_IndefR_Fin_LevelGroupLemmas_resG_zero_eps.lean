-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.resG_zero_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:30:55.512498+00:00
-- url     : https://prove2.me/submissions/2f9011bb-188b-4e02-87b5-886a214f4290

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_cb.hex_fd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resM_zero_left
import Theorems.hex_cc.hex_72.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_gaExt
import Theorems.hex_b3.hex_3f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) {ε ε' : AF D.host.F}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (g : GA D V) : resG V 0 g = 1 := by
  apply gaExt
  rw [mt_resG V IsIdempotentElem.zero, map_zero, resM_zero_left, mtG_one]
end Formalism.IndefR.Fin.LevelGroupLemmas
