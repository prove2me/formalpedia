-- Prove2me | solution 1 for GlobalTheory.WachPlace.colL_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:43:55.679764+00:00
-- url     : https://prove2.me/submissions/775d4c21-518e-422c-8dcb-8820d18e03f9

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
import Theorems.hex_9a.hex_0a.Thm_GlobalTheory_WachPlace_linL_mul
import Theorems.hex_f3.hex_5c.Thm_GlobalTheory_WachPlace_colL_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace
variable {F : Type} [Field F] {a b c : ℕ}
namespace GlobalTheory.WachPlace
theorem _root_.solution (A : Mx F⟦X⟧ a b) {B : Mx F⟦X⟧ b c} (h : lrank B = b) : colL (A * B) = colL A := by
  rw [colL, linL_mul]
  exact LinearMap.range_comp_of_range_eq_top _ (colL_eq_top h)
end GlobalTheory.WachPlace
