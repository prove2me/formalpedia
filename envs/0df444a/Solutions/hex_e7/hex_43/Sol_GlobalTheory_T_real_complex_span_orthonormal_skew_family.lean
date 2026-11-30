-- Prove2me | solution 1 for GlobalTheory.T.real_complex_span_orthonormal_skew_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:06:50.054326+00:00
-- url     : https://prove2.me/submissions/0bb5fad2-4108-435b-90a3-ce3051c797f0

import Mathlib
import Definitions.hex_6a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealComplexSpanOrthonormalSkewFamily
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_c1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealComplexSpanOrthonormalSkewFamilyStatement
import Theorems.hex_1a.hex_ef.Thm_GlobalTheory_SkewSpan_real_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n d : ℕ) (ε : Fin n → Bool) (B : Fin d → Matrix (Fin n) (Fin n) ℂ) (s : Set (Fin d)), (∀ i k, (B i * (B k)ᴴ).trace = if i = k then 1 else 0) → (∀ i, Formalism.REAL.inG ε (B i)) → (∀ X, (X ∈ Submodule.span ℂ (B '' s) ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (B '' s)) ∧ (∀ X ∈ Submodule.span ℂ (B '' s), ∀ i, i ∉ s → (X * (B i)ᴴ).trace = 0) ∧ ∀ X i, (Formalism.REAL.Jm ε * Xᴴ * Formalism.REAL.Jm ε * (B i)ᴴ).trace = - starRingEnd ℂ (X * (B i)ᴴ).trace := by
  first | exact @GlobalTheory.SkewSpan.real_span | exact GlobalTheory.SkewSpan.real_span | (intros; apply GlobalTheory.SkewSpan.real_span <;> assumption)
end _root_.GlobalTheory.T
