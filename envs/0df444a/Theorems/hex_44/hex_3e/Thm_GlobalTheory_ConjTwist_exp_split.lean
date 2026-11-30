-- Prove2me | Theorems.hex_44.hex_3e.Thm_GlobalTheory_ConjTwist_exp_split
-- name    : GlobalTheory.ConjTwist.exp_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:02:08.512515+00:00
-- url     : https://prove2.me/theorems/443e6fd3-416a-5d39-a196-397d327042ea
-- title:
--   Conj Twist: exp split
-- statement:
--   The Conj Twist construction uses the exp split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetTwistedConjugateIsKTypeOfReversed.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetTwistedConjugateIsKTypeOfReversed.lean#L141-L146

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_81.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjTwist
variable {k : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.ConjTwist.exp_split (x : ℤ) (μ θ : Fin k → ℝ) :
    Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) =
      (tor θ).det ^ x * Complex.exp (((∑ a, ((x : ℝ) - μ a) * -θ a : ℝ) : ℂ) * Complex.I) := by sorry
