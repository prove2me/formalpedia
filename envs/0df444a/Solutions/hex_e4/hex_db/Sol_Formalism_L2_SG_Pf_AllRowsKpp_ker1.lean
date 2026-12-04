-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKpp.ker1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:10:02.160805+00:00
-- url     : https://prove2.me/submissions/464c68fe-355c-4e05-ad0e-1577938c44b4

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_c3.hex_6e.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_rhoX_eq_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
open PI.MassDataKppVolLemmas
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsKpp
theorem _root_.solution : (KgSub X).subgroupOf (KSub X.B.I) = (rhoX X).ker := by
  ext x
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, rhoX_eq_one_iff]
  rfl
end Formalism.L2.SG.Pf.AllRowsKpp
