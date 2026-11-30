-- Prove2me | solution 1 for GlobalTheory.Harm.rowHighest_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:46:18.598892+00:00
-- url     : https://prove2.me/submissions/1ac88599-19e7-4705-8e7d-a189c71205b3

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Theorems.hex_b2.hex_50.Thm_GlobalTheory_Harm_basePoly_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype T] (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
include h
namespace GlobalTheory.Harm
theorem _root_.solution [Nontrivial R] :
    (rowHighest R c c' : Submodule R (Poly R T p q (Fin n))) ≠ ⊥ := fun e =>
  basePoly_ne_zero h c c' (by simpa [e] using basePoly_mem_rowHighest (R := R) h c c')
end GlobalTheory.Harm
