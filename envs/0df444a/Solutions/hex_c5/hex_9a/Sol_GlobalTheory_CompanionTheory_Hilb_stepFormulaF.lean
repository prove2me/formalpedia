-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hilb.stepFormulaF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:54:53.398768+00:00
-- url     : https://prove2.me/submissions/e643f548-7100-4313-89c4-f23d801fa270

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_CompanionTheory_Hilb_formulaF_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs.Hilb
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace GlobalTheory.CompanionTheory.Hilb
theorem _root_.solution (hDatum : StepDatum) : StepFormulaF := by
  intro n ε lam T Ψ hP hst hU g hg v v'
  exact formulaF_of hP (hDatum n ε lam T Ψ hP) hst hU hg v v'
end GlobalTheory.CompanionTheory.Hilb
