-- Prove2me | solution 1 for Formalism.IndefR.Eqv.symplOH_fin_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:21:48.701523+00:00
-- url     : https://prove2.me/submissions/4267d728-0767-4e38-afb6-1ce7b9be5752

import Definitions.hex_7a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobFrame
import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
import Theorems.hex_4c.hex_af.Thm_Formalism_IndefR_Eqv_eInf_mul_eFin
import Theorems.hex_c2.hex_c7.Thm_Formalism_IndefR_Eqv_symplOH_smul_right
import Theorems.hex_da.hex_96.Thm_Formalism_IndefR_Eqv_symplOH_smul_left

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
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (u y : WO S T) (hu : eFin D • u = u) (hy : eInf D • y = y) : symplOH S T u y = 0 := by

  rw [← hu, ← hy, symplOH_smul_left, symplOH_smul_right, ← mul_assoc, mul_comm (eFin D) (eInf D), eInf_mul_eFin,
    zero_mul]
end Formalism.IndefR.Eqv
