-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.vPP1_le_kapPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:10:51.103141+00:00
-- url     : https://prove2.me/submissions/de58caa4-1168-4770-ba43-023802364298

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l g h ell : ℕ) {w₁ w₂ w₃ : Finset ℤ} (h₁ : w₁ ∈ wins g h)
    (h₂ : w₂ ∈ wins g h) (h₃ : w₃ ∈ wins g h) :
    vPP1 l ell (w₁ ∪ w₂ ∪ w₃) ≤ kapPar l g h ell := by
  unfold kapPar
  exact Finset.le_sup (f := fun w : Finset ℤ × Finset ℤ × Finset ℤ => vPP1 l ell (w.1 ∪ w.2.1 ∪ w.2.2))
    (b := (w₁, w₂, w₃)) (Finset.mem_product.2 ⟨h₁, Finset.mem_product.2 ⟨h₂, h₃⟩⟩)
end Formalism.MainNotions.WachCoordinates
