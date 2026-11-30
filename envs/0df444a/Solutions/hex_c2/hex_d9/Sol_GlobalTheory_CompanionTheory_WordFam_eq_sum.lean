-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WordFam.eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:01:04.543966+00:00
-- url     : https://prove2.me/submissions/4bff418b-846a-4e4a-88ff-9ce02ba3f023

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_52.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactExhaustionStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordFam
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs.K
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace GlobalTheory.CompanionTheory.WordFam
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ) {x : smD ε (rreg ε)} {m : ℕ} {a : AS T m}
    (h : (x : L2 ε) = actL T Ψ a) : x = ∑ y, cD hP (ofW y) (a y) :=
  Subtype.ext (by rw [h, actL_eq hP, Submodule.coe_sum])
end GlobalTheory.CompanionTheory.WordFam
