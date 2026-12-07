-- Prove2me | Theorems.hex_26.hex_bc.Thm_GlobalTheory_LineDerWord_hasDerivAt_foldr_lineDer_translate
-- name    : GlobalTheory.LineDerWord.hasDerivAt_foldr_lineDer_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:36.096639+00:00
-- url     : https://prove2.me/theorems/26bcac3c-ab91-5aea-ad7d-c9664a997fae
-- title:
--   Line Der Word: has Deriv At foldr line Der translate
-- statement:
--   The Line Der Word construction uses the has Deriv At foldr line Der translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L137-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L137-L160

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_44.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LineDerWord

theorem GlobalTheory.LineDerWord.hasDerivAt_foldr_lineDer_translate : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (f : GAd σ J → ℂ), IsSm σ J f →
    ∀ l : List (ℝ → GAd σ J), (∀ β ∈ l, IsRealLine σ J β) → ∀ γ : ℝ → GAd σ J, IsRealLine σ J γ → ∀ g,
      HasDerivAt (fun t : ℝ => l.foldr lineDer (fun x => f (x * γ t)) g) (l.foldr lineDer (lineDer γ f) g) 0 := by sorry
