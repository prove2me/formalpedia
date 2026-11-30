-- Prove2me | solution 1 for GlobalTheory.MeanDual.LatticeDual.exists_int_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:40:45.161723+00:00
-- url     : https://prove2.me/submissions/b9ef5a36-0eda-4f91-b7a3-c6078f4bb2a0

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeSmulMem
import Definitions.hex_96.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTranspose
import Theorems.hex_40.hex_42.Thm_GlobalTheory_IntegralMultiple_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual GlobalTheory.MeanDual.LatticeDual
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.MeanDual.LatticeDual
theorem _root_.solution {j : ℕ} (Λ : Submodule (𝓞 E) (Fin j → E))
    (hΛ : Submodule.IsLattice E Λ) (x : Fin j → E) : ∃ n : ℤ, n ≠ 0 ∧ (n : E) • x ∈ Λ := by
  first
  | exact @_root_.GlobalTheory.IntegralMultiple.main
  | exact _root_.GlobalTheory.IntegralMultiple.main
  | (apply _root_.GlobalTheory.IntegralMultiple.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.IntegralMultiple.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.IntegralMultiple.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.IntegralMultiple.main ..)
end GlobalTheory.MeanDual.LatticeDual
