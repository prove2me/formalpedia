-- Prove2me | solution 1 for GlobalTheory.UnipCoefInt.isCompact_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:07:09.026801+00:00
-- url     : https://prove2.me/submissions/c45b4488-ba43-4faf-8cc2-d333fa482036

import Mathlib
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_8b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnipotentRadicalCoefficientCoinvariantEq
import Theorems.hex_3e.hex_e6.Thm_GlobalTheory_SplitWeil_isCompact_cball


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel GlobalTheory.SplitWeil GlobalTheory.StepData
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.UnipCoefInt
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.UnipCoefInt
theorem _root_.solution (a b : ℕ) (s : kˣ) : IsCompact (box a b s) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_cball s
end GlobalTheory.UnipCoefInt
