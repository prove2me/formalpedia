-- Prove2me | solution 1 for GlobalTheory.HorSmooth.contDiffOn_flat_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:29:32.845293+00:00
-- url     : https://prove2.me/submissions/5597d1d1-f63b-41d3-8f04-9fede251c0a3

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_f1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmooth
import Theorems.hex_21.hex_1a.Thm_GlobalTheory_FlatSmooth_contDiffOn_flat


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HorSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.HorSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) (i : Fin g) :
    ContDiffOn ℝ ∞ (fun P : Pt E g => flat τ P (Sum.inl i)) (cov B g) :=
  (contDiffOn_pi.1 (GlobalTheory.FlatSmooth.contDiffOn_flat hτ)) (Sum.inl i)
end GlobalTheory.HorSmooth
