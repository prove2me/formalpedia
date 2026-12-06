-- Prove2me | solution 2 for GlobalTheory.T.eq_arithmeticGroup_mul_scalar_of_moved_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:17.008263+00:00
-- url     : https://prove2.me/submissions/82ca2d4d-92aa-48a7-8255-121b8a9130e7

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqArithmeticGroupMulScalarOfMovedFrames
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_05.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqArithmeticGroupMulScalarOfMovedFramesStatement
import Theorems.hex_91.hex_64.Thm_GlobalTheory_LevModel_eq_mul_scalar_of_moved


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X₂ X : Data E r) (δ h : GL (Fin r) E), X₂.Ψ = X.Ψ → (∀ x ∈ X₂.dom, ∀ x' : Frame X.Ψ r, GlobalTheory.LevModel.Moved X₂ X δ x x' → ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact h x' = rmul (lact γ x') b) → ∃ γ ∈ X.Γ, ∃ ζ : E, (h : Matrix (Fin r) (Fin r) E) = (γ : Matrix (Fin r) (Fin r) E) * Matrix.scalar (Fin r) ζ := by
  first | exact @GlobalTheory.LevModel.eq_mul_scalar_of_moved | exact GlobalTheory.LevModel.eq_mul_scalar_of_moved | (intros; apply GlobalTheory.LevModel.eq_mul_scalar_of_moved <;> assumption)
end _root_.GlobalTheory.T
