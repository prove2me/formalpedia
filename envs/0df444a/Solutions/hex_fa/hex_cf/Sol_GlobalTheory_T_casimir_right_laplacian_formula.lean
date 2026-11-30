-- Prove2me | solution 1 for GlobalTheory.T.casimir_right_laplacian_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:59:58.964935+00:00
-- url     : https://prove2.me/submissions/f8f4b49f-a6aa-438b-82d0-126defde97df

import Mathlib
import Definitions.hex_40.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirRightLaplacianFormula
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_60.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirRightLaplacianFormulaStatement
import Theorems.hex_b5.hex_04.Thm_GlobalTheory_CompanionTheory_WaveSpd_om_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (E : KMod n), ∃ A : E.V →L[ℂ] E.V, ∀ f ∈ CE E, ∀ g ∈ GLs n, Om f g = (1 / 4 : ℂ) • ∑ p : Ix n, Rd (hm p) (Rd (hm p) f) g + A (f g) := by
  first | exact @GlobalTheory.CompanionTheory.WaveSpd.om_section | exact GlobalTheory.CompanionTheory.WaveSpd.om_section | (intros; apply GlobalTheory.CompanionTheory.WaveSpd.om_section <;> assumption)
end _root_.GlobalTheory.T
