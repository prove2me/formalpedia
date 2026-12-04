-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepLifts.rep_of_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:05:47.164697+00:00
-- url     : https://prove2.me/submissions/a7233b63-8a7b-4de1-9c19-7f8578cba848

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_add
import Theorems.hex_59.hex_70.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_d
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_mem_FC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepLifts
open GlobalTheory.CompanionTheory.CupRep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
namespace GlobalTheory.CompanionTheory.RepLifts
theorem _root_.solution : ∀ {m : ℕ} {z z' : CH.Cn (CH.modF Φ.A) m} {c : CH.H (sq (Fil (m : ℤ)) (Fil ((m : ℤ) + 1))) m},
    IsBd Fil m (z' - z) → CrystallineSemistableComparison.Pb.Rep (Fil (m : ℤ)) (Fil ((m : ℤ) + 1)) z c →
    CrystallineSemistableComparison.Pb.Rep (Fil (m : ℤ)) (Fil ((m : ℤ) + 1)) z' c
  | 0, z, z', c, hb, h => by
    have e : z' = z := sub_eq_zero.1 hb
    rw [e]
    exact h
  | n + 1, z, z', c, hb, h => by
    obtain ⟨H, hH, e⟩ := hb
    have h2 := rep_add h (rep_d (a := Fil ((n + 1 : ℕ) : ℤ)) (b := Fil (((n + 1 : ℕ) : ℤ) + 1)) H (mem_FC.1 hH))
    rw [add_zero] at h2
    have e' : z' = z + CH.d _ n H := by rw [← e]; abel
    rw [e']
    exact h2
end GlobalTheory.CompanionTheory.RepLifts
