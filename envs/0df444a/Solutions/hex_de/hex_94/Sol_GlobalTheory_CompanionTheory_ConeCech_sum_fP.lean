-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.sum_fP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:03:45.475043+00:00
-- url     : https://prove2.me/submissions/ed09d965-36a6-4537-a7c3-f716bdf0e0f7

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_58.hex_e7.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_E

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.ConeCech
theorem _root_.solution (z : Co A 2) {p : ℕ} (β : Fin (p + 2) → Co A 1) (k q : ℕ) (h : 2 * k + (p + 1) = q) :
    ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • fP A z (β ∘ j.succAbove) k q h = - gP A z β k q h := by
  unfold fP gP
  rw [← map_neg, ← aL_E, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  rfl
end GlobalTheory.CompanionTheory.ConeCech
