-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEnd.step_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:16.528046+00:00
-- url     : https://prove2.me/submissions/10d2f218-2ae6-4f6b-b7cc-32d34d8aa8ab

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_e9.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingAlongIdealFiltration
import Theorems.hex_60.hex_05.Thm_GlobalTheory_CompanionTheory_TowerEnd_cl_surj
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_CompanionTheory_TowerEnd_cl_eq_zero
import Theorems.hex_dc.hex_25.Thm_GlobalTheory_CompanionTheory_TowerEnd_d_cl
import Theorems.hex_0c.hex_4c.Thm_GlobalTheory_CompanionTheory_TowerEnd_cl_sub
import Theorems.hex_8f.hex_2c.Thm_GlobalTheory_CompanionTheory_TowerEnd_d_cl_zero
import Theorems.hex_33.hex_d8.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEnd
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.TowerEnd
theorem _root_.solution (a b : IdF A) {n : ℕ} (h : Subsingleton (CH.H (sq a b) (n + 1))) {z : Q A (n + 1)} (hz : Vals a z)
    (hd : dQ A (n + 1) z = 0) : ∃ y : Q A n, Vals a y ∧ Vals b (z - dQ A n y) := by
  have hc := d_cl_zero a b hz hd
  have h0 : (CH.cx (sq a b)).cls (cl a b z hz) hc = 0 := Subsingleton.elim _ _
  obtain ⟨f, hf⟩ := (CechClassBoundaries.mem_Bs _).1 ((CechClassBoundaries.cls_eq_zero _ _).1 h0)
  obtain ⟨y, hy, rfl⟩ := cl_surj a b f
  refine ⟨y, hy, cl_eq_zero a b (hx := hz.sub hy.dQ) ?_⟩
  rw [cl_sub a b hz hy.dQ, ← d_cl a b y hy]
  exact sub_eq_zero.2 hf.symm
end GlobalTheory.CompanionTheory.TowerEnd
