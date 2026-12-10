-- Prove2me | solution 1 for GlobalTheory.T.harishChandra_uniform_smoothing_test_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:26.945501+00:00
-- url     : https://prove2.me/submissions/135a55dc-f029-4514-8ea8-1e435292df16

import Mathlib
import Definitions.hex_3b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunction
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_af.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunctionStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_93.hex_0b.Thm_GlobalTheory_HCAlphaEll_exists_alpha_smoothing
import Theorems.hex_67.hex_1e.Thm_GlobalTheory_HCAlphaEll_foldr_replicate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ (χ : Module.End ℂ (Sm E a) → ℂ) (N : ℕ) (ν : Measure (Lie E a)), ν.IsAddHaarMeasure → ∃ α : Lie E a → ℂ, IsTest (invSet E a) α ∧ ∀ φ ∈ formsGL E a L W {χ} N, smoothing ν α φ.1 = φ.1 := by
  first | exact @GlobalTheory.HCAlphaEll.exists_alpha_smoothing | exact GlobalTheory.HCAlphaEll.exists_alpha_smoothing | (intros; apply GlobalTheory.HCAlphaEll.exists_alpha_smoothing <;> assumption) | exact @GlobalTheory.HCAlphaEll.foldr_replicate | exact GlobalTheory.HCAlphaEll.foldr_replicate | (intros; apply GlobalTheory.HCAlphaEll.foldr_replicate <;> assumption)
end _root_.GlobalTheory.T
