-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Prism.prism_term_upper_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:42:10.88299+00:00
-- url     : https://prove2.me/submissions/c2b832c2-51c8-49a5-b387-452c8aaf1c87

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_7a.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryFormula
import Theorems.hex_0d.hex_ff.Thm_GlobalTheory_CompanionTheory_HopfC_Prism_val_sI
import Theorems.hex_f2.hex_d5.Thm_GlobalTheory_CompanionTheory_HopfC_Prism_val_pa
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_f9.hex_f5.Thm_GlobalTheory_CompanionTheory_HopfC_bv_congr
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Prism
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
namespace GlobalTheory.CompanionTheory.HopfC.Prism
theorem _root_.solution {n : ℕ} (w : Cn (box F) (n + 1)) (k j : ℕ) (hk : k < n + 1) (hkj : k < j) (hj : j < n + 2) :
    aT F w k (j + 1) = bT F w k j := by
  rw [aT, bT, dif_pos (by omega), dif_pos (by omega)]
  refine bv_congr (fun t ↦ ?_) (fun t ↦ ?_) w
  · apply Fin.ext
    simp only [OrderHom.comp_coe, Function.comp_apply, val_sI, val_dl]
    grind
  · apply Fin.ext
    simp only [OrderHom.comp_coe, Function.comp_apply, val_pa, val_dl]
    grind
end GlobalTheory.CompanionTheory.HopfC.Prism
