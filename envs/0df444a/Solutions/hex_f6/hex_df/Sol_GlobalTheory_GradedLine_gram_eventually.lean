-- Prove2me | solution 1 for GlobalTheory.GradedLine.gram_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:29:23.675346+00:00
-- url     : https://prove2.me/submissions/97bdc27b-d8c1-49df-8ce5-8150fb5d5a50

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_cd.hex_51.Thm_GlobalTheory_GradedLine_gram_eq_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.GradedLine
theorem _root_.solution (hF : IsFlagFamily Y U π A) (he : IsUnitaryFlagFrame Y H π A e)
    {y : E} (hy : y ∈ Y) :
    (fun x => H (π x)) =ᶠ[𝓝 y] fun x => ((e x)⁻¹)ᵀ * ((e x)⁻¹)ᴴᵀ :=
  Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun _ hx => gram_eq_inv he hx
end GlobalTheory.GradedLine
