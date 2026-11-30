-- Prove2me | solution 1 for GlobalTheory.T.local_character_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:38:11.499339+00:00
-- url     : https://prove2.me/submissions/aabc488c-734c-4627-8225-cfdc437ee70a

import Mathlib
import Definitions.hex_03.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterUnitary
import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_33.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterUnitaryStatement
import Theorems.hex_b4.hex_b6.Thm_GlobalTheory_addChar_norm_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (ψ0 : AddChar k ℂ), Continuous ψ0 → ∀ x : k, ‖ψ0 x‖ = 1 := by
  first | exact @GlobalTheory.addChar_norm_eq_one | exact GlobalTheory.addChar_norm_eq_one | (intros; apply GlobalTheory.addChar_norm_eq_one <;> assumption)
end _root_.GlobalTheory.T
