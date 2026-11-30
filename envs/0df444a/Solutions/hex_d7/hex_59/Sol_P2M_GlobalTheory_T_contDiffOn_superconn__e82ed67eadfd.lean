-- Prove2me | solution 1 for P2M_GlobalTheory_T_contDiffOn_superconn__e82ed67eadfd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:16:37.008806+00:00
-- url     : https://prove2.me/submissions/521dcd97-13a5-4e41-b839-eea3d6c86a26

import Mathlib
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnStatement
import Theorems.hex_f1.hex_8c.Thm_GlobalTheory_FlatSmooth_main
import Theorems.hex_c9.hex_48.Thm_GlobalTheory_SuperconnSmooth_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ {h : Pt E g → ℝ}, ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ∀ (β : Fin n → E) (u : ℝ) {σ : Pt E g → Ext (n + n + g)}, ContDiffOn ℝ ∞ σ (cov B g) → ContDiffOn ℝ ∞ (superconn τ h β u σ) (cov B g) := by
  first | exact @GlobalTheory.SuperconnSmooth.main | exact GlobalTheory.SuperconnSmooth.main | (intros; apply GlobalTheory.SuperconnSmooth.main <;> assumption)
end _root_.GlobalTheory.T
