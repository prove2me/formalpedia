-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Prism.homotopy_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:08:35.484211+00:00
-- url     : https://prove2.me/submissions/dafdba0d-5e54-4d39-a1c1-b6a19123fc34

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
import Theorems.hex_60.hex_2b.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_P_cof
import Theorems.hex_06.hex_a9.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_lab_comp
import Theorems.hex_bc.hex_3c.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_val_succAbove
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Prism
variable {R : Type} [CommRing R] {D : Type} [Category.{0} D] (G : D ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.Hodge.Prism
theorem _root_.solution (f : Cn (Cyl G) 0) :
    hop G 0 (dn (Cyl G) 0 f) = P G (𝟙 _) (lab 1 0) f - P G (𝟙 _) (lab 1 1) f := by
  have hl1 : (lab 2 1).comp (Fin.succAboveOrderEmb (0 : Fin 2)).toOrderHom = lab 1 0 :=
    lab_comp _ _ _ fun x ↦ by rw [val_succAbove]; simp
  have hl2 : (lab 2 1).comp (Fin.succAboveOrderEmb (1 : Fin 2)).toOrderHom = lab 1 1 :=
    lab_comp _ _ _ fun x ↦ by rw [val_succAbove]; simp
  have e0 : (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)) = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_self (i := (0 : Fin 1))
  have e1 : (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)) = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 1))
  simp [dn, hop, Fin.sum_univ_two, P_cof, hl1, hl2, e0, e1, sub_eq_add_neg]
end GlobalTheory.CompanionTheory.Hodge.Prism
