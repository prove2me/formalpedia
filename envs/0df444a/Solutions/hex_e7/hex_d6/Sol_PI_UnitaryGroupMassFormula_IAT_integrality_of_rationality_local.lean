-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.integrality_of_rationality_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:29.616529+00:00
-- url     : https://prove2.me/submissions/352c855f-0aaf-458c-b7d7-b5c99eb1ee0a

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
import Theorems.hex_4d.hex_39.Thm_PI_UnitaryGroupMassFormula_IAT_mem_Bw_iff
import Theorems.hex_ff.hex_15.Thm_PI_UnitaryGroupMassFormula_IAT_mem_S_of_val
import Theorems.hex_09.hex_76.Thm_PI_UnitaryGroupMassFormula_IAT_val_of_mem_S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) (hR : HeckeRationalLevelZero D u) (hU : UpValInt0 T) (hD : DnValInt0 T) : HeckeIntegralLevelZero D u := by
  intro w hw hs v
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ := (hR v x).1
    refine ⟨y, mem_S_of_val T hw y ?_, hy⟩
    rw [hy]
    exact hU w hw hs v x ((mem_Bw_iff T hw hs v x).1 hx)
  · obtain ⟨y, hy⟩ := (hR v x).2
    refine ⟨y, (mem_Bw_iff T hw hs v y).2 ?_, hy⟩
    rw [hy]
    exact hD w hw hs v x (val_of_mem_S T hw x hx)
end PI.UnitaryGroupMassFormula.IAT
