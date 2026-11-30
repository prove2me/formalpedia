-- Prove2me | solution 1 for GlobalTheory.T.dbar_plus_adjoint_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:06.735018+00:00
-- url     : https://prove2.me/submissions/2ace6ce9-9526-4442-af84-a533d16deb5b

import Mathlib
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmooth
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_97.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmoothStatement
import Theorems.hex_c1.hex_6e.Thm_GlobalTheory_DbarSmooth_dbar_add_adj_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) → ContDiffOn ℝ ∞ (fun Q => dbarV s Q + dbarAdj τ h s Q) (cov B g) := by
  first | exact @GlobalTheory.DbarSmooth.dbar_add_adj_smooth | exact GlobalTheory.DbarSmooth.dbar_add_adj_smooth | (intros; apply GlobalTheory.DbarSmooth.dbar_add_adj_smooth <;> assumption)
end _root_.GlobalTheory.T
