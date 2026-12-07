-- Prove2me | solution 1 for GlobalTheory.T.line_derivative_comm_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:18.283792+00:00
-- url     : https://prove2.me/submissions/448f44db-f5bc-4239-b984-298cd2a7486b

import Mathlib
import Definitions.hex_44.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslate
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_a6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslateStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_26.hex_bc.Thm_GlobalTheory_LineDerWord_hasDerivAt_foldr_lineDer_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (f : GAd σ J → ℂ), IsSm σ J f →
    ∀ l : List (ℝ → GAd σ J), (∀ β ∈ l, IsRealLine σ J β) → ∀ γ : ℝ → GAd σ J, IsRealLine σ J γ → ∀ g,
      HasDerivAt (fun t : ℝ => l.foldr lineDer (fun x => f (x * γ t)) g) (l.foldr lineDer (lineDer γ f) g) 0 := by
  first | exact @GlobalTheory.LineDerWord.hasDerivAt_foldr_lineDer_translate | exact GlobalTheory.LineDerWord.hasDerivAt_foldr_lineDer_translate | (intros; apply GlobalTheory.LineDerWord.hasDerivAt_foldr_lineDer_translate <;> assumption)
end _root_.GlobalTheory.T
