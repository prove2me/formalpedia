-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.d_fP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:00:44.221497+00:00
-- url     : https://prove2.me/submissions/a1a4c82e-a6a8-4a95-87e4-99b113bb4ac4

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_61.hex_ad.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_closed
import Theorems.hex_27.hex_88.Thm_GlobalTheory_CompanionTheory_ConeCech_pow_closed
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc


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
theorem _root_.solution (z : Co A 2) (hz : CH.d _ 2 z = 0) {p : ℕ} (β : Fin (p + 1) → Co A 1) (hβ : ∀ i, CH.d _ 1 (β i) = z)
    (k q : ℕ) (h : 2 * k + (p + 1) = q) : CH.d _ q (fP A z β k q h) = gP A z β (k + 1) (q + 1) (by omega) := by
  unfold fP gP
  rw [P.leibniz, pow_closed A z hz, P.leibniz, aL_closed A β (fun i j => by rw [hβ, hβ]), hβ, pow_mul]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero, zero_add, neg_one_sq, one_pow, one_smul]
  exact (Auxff.assoc A _ _ _ _ _ _ _).symm
end GlobalTheory.CompanionTheory.ConeCech
