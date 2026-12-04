-- Prove2me | solution 1 for GlobalTheory.Per.AinfComplete.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:32:14.30107+00:00
-- url     : https://prove2.me/submissions/904e2c30-d96c-41ad-aab2-54eac8e8f836

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Theorems.hex_d1.hex_fb.Thm_GlobalTheory_Per_AinfComplete_perfection_isUnit
import Theorems.hex_d7.hex_d3.Thm_GlobalTheory_Per_AinfComplete_perfection_haus
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_Per_AinfComplete_perfection_tails
import Theorems.hex_9f.hex_db.Thm_GlobalTheory_Per_AinfComplete_witt_isUnit
import Theorems.hex_27.hex_4e.Thm_GlobalTheory_Per_AinfComplete_witt_complete
import Theorems.hex_45.hex_ec.Thm_GlobalTheory_Per_AinfComplete_nilpotent_of_not_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.AinfComplete
namespace GlobalTheory.Per.AinfComplete
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ y : Ainf l, ¬ IsUnit y →
    IsAdicComplete (Ideal.span {((l : ℕ) : Ainf l), y}) (Ainf l) ∧
      IsAdicComplete (Ideal.span {y}) (Ainf l) := by
  intro l _ y hy
  have h1 : IsNilpotent (Perfection.coeff (ModP (OC l) l) l 0 (WittVector.constantCoeff y)) :=
    nilpotent_of_not_isUnit l _ fun h => hy (witt_isUnit y (perfection_isUnit _ h))
  exact witt_complete y (perfection_tails h1) (perfection_haus h1)
end GlobalTheory.Per.AinfComplete
