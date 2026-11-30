-- Prove2me | solution 1 for GlobalTheory.T.partial_fraction_coefficient_signs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:17:08.557197+00:00
-- url     : https://prove2.me/submissions/58add324-8521-421b-bd06-df429c0dd3be

import Mathlib
import Definitions.hex_a8.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionCoefficientSigns
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_65.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionCoefficientSignsStatement
import Theorems.hex_b0.hex_1a.Thm_GlobalTheory_CompanionTheory_RgHeSign_pfSign


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m : ℕ} (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ), Function.Injective (Sum.elim d d') → (∀ i, 0 < (-1 : ℝ) ^ above d d' (d i) * pfD d d' i) ∧ ∀ j, 0 < (-1 : ℝ) ^ above d d' (d' j) * pfR d d' j := by
  first | exact @GlobalTheory.CompanionTheory.RgHeSign.pfSign | exact GlobalTheory.CompanionTheory.RgHeSign.pfSign | (intros; apply GlobalTheory.CompanionTheory.RgHeSign.pfSign <;> assumption)
end _root_.GlobalTheory.T
