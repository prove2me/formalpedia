-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.model_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:47.722609+00:00
-- url     : https://prove2.me/submissions/28674260-905b-4dc4-945b-67ee1b2cee82

import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_9b.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTAmgm
import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
import Theorems.hex_c1.hex_8e.Thm_Formalism_BasicNotions_HSpace_frame_of_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
theorem _root_.solution (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK)
    (hpos : S.IsPosDef) : Nonempty (Model S) := by
  have h : ∀ σ : E →+* ℂ, ∃ Y : Matrix (Fin S.rank) (Fin S.rank) ℂ,
      ∀ y : S.V, ∑ i, ‖(Y *ᵥ fun j ↦ σ (S.frame.repr y j)) i‖ ^ 2 = (σ (S.hT y y)).re := by
    intro σ
    have hs := hsig σ
    rw [hpos σ] at hs
    obtain ⟨Y, -, hY⟩ := S.frame_of_pos σ (fun a ↦ hσ σ a) hs
    exact ⟨Y, hY⟩
  choose Y hY using h
  exact ⟨⟨Y, hY⟩⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
