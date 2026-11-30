-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.strIn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:52:18.16286+00:00
-- url     : https://prove2.me/submissions/6cbca542-0821-4c37-b6e7-69d44911f129

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_c4.hex_64.Thm_GlobalTheory_Amp_StabHaar_strIn_zero
import Theorems.hex_01.hex_46.Thm_GlobalTheory_Amp_StabHaar_mem_strIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (β : Fin r → ℕ) (x y : UTin β → ℂ) : strIn β x * strIn β y ∈ Set.range (strIn β) := by
  refine mem_strIn β _ fun a b h => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : a < c ∧ β a = β c
  · rw [strIn_zero β y fun h2 => h ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩, mul_zero]
  · rw [strIn_zero β x h1, zero_mul]
end GlobalTheory.Amp.StabHaar
