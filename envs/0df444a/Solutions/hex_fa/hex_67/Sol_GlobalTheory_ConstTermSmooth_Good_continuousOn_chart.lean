-- Prove2me | solution 1 for GlobalTheory.ConstTermSmooth.Good.continuousOn_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:17:04.980865+00:00
-- url     : https://prove2.me/submissions/2cfedb21-28fd-4a85-af3e-c461815166b1

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Theorems.hex_3b.hex_b1.Thm_GlobalTheory_ConstTermSmooth_continuousOn_chart
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ConstTermSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.ConstTermSmooth
namespace Good
theorem _root_.solution {φ : Sm E a} (h : Good φ) :
    ContinuousOn (fun p : GA E a × Lie E a => chart φ.1 p.1 p.2) (Set.univ ×ˢ invSet E a) :=
  ConstTermSmooth.continuousOn_chart (ContAut.continuous_of_isOpen_stab E a φ h.2)
end Good
end GlobalTheory.ConstTermSmooth
