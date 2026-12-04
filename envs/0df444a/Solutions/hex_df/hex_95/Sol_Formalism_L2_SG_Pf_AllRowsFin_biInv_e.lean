-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsFin.biInv_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:56:38.909006+00:00
-- url     : https://prove2.me/submissions/daab52ed-87a6-4963-b34c-7b4771f7576c

import Mathlib
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsConv
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Theorems.hex_ee.hex_f7.Thm_Formalism_L2_SG_Pf_one_mem_Kg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsFin
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsConv
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsFin
theorem _root_.solution : BiInv X X.B.e := by
  refine ⟨X.B.e_adm.2.2.2.2.1, fun x n hn => ?_, fun x n hn => ?_⟩
  · have := X.B.e_adm.2.2.2.2.2.1 x 1 (Formalism.L2.SG.AllRowsOf.one_mem_Kg X) n hn
    rwa [one_mul] at this
  · have := X.B.e_adm.2.2.2.2.2.1 x n hn 1 (Formalism.L2.SG.AllRowsOf.one_mem_Kg X)
    rwa [mul_one] at this
end Formalism.L2.SG.Pf.AllRowsFin
