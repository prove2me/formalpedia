-- Prove2me | solution 1 for GlobalTheory.LastStepParam.entry_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:37.006486+00:00
-- url     : https://prove2.me/submissions/afec63b9-1a60-4a32-a96e-2278c53f9568

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastStepParam
namespace GlobalTheory.LastStepParam
theorem _root_.solution {R : Ranks} (P : HCParam R) (k : Fin R.m) (hk : (k : ℕ) + 1 = R.m) (y : ℚ) :
    IsEntry P R.m y ↔ IsEntry P k y ∨ ∃ a : ℕ, a < R.t ∧ y = -P.e k + ((R.t : ℚ) - 1) / 2 - a := by
  constructor
  · rintro (h | h | ⟨i, -, h⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · by_cases hi : (i : ℕ) < k
      · exact .inl (.inr (.inr ⟨i, hi, h⟩))
      · have : i = k := Fin.ext (by have := i.2; omega)
        subst this
        exact .inr h
  · rintro ((h | h | ⟨i, -, h⟩) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨i, i.2, h⟩)
    · exact .inr (.inr ⟨k, k.2, h⟩)
end GlobalTheory.LastStepParam
