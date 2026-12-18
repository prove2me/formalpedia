-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_Jmul.inPow_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T10:51:26.311096+00:00
-- url     : https://prove2.me/submissions/81fbf733-57cc-4345-a7c5-b7d6babb9950

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_da.hex_35.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_P_Jmul
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero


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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_Jmul
namespace UpperTheory.TNZ.Grp.P_Jmul
theorem _root_.solution (a : ℕ) : InPow a (0 : k) := ⟨0, zero_mem _, map_zero _⟩
end UpperTheory.TNZ.Grp.P_Jmul
