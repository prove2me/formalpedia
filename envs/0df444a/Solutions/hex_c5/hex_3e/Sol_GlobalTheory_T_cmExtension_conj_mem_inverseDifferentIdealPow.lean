-- Prove2me | solution 1 for GlobalTheory.T.cmExtension_conj_mem_inverseDifferentIdealPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:04:42.809927+00:00
-- url     : https://prove2.me/submissions/bea41371-0adc-423a-a37b-db2449f7f688

import Mathlib
import Definitions.hex_e0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmExtensionConjMemInverseDifferentIdealPow
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_c6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmExtensionConjMemInverseDifferentIdealPowStatement
import Theorems.hex_4d.hex_89.Thm_GlobalTheory_SnMass_VolN_conj_mem_dInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (j : ℕ) (x : E), x ∈ dInv E j → σ x ∈ dInv E j := by
  first | exact @GlobalTheory.SnMass.VolN.conj_mem_dInv | exact GlobalTheory.SnMass.VolN.conj_mem_dInv | (intros; apply GlobalTheory.SnMass.VolN.conj_mem_dInv <;> assumption)
end _root_.GlobalTheory.T
