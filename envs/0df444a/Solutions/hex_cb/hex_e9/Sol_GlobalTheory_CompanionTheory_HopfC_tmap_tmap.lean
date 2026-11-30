-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.tmap_tmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:59:31.542002+00:00
-- url     : https://prove2.me/submissions/fb6ee971-e41e-4e6f-9fba-0fb5584a5647

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution {A A' A'' B B' B'' : Type} [CommRing A] [CommRing A'] [CommRing A''] [CommRing B] [CommRing B']
    [CommRing B''] [Algebra R A] [Algebra R A'] [Algebra R A''] [Algebra R B] [Algebra R B'] [Algebra R B'']
    (f : A →ₐ[R] A') (f' : A' →ₐ[R] A'') (g : B →ₐ[R] B') (g' : B' →ₐ[R] B'') (t : A ⊗[R] B) :
    Algebra.TensorProduct.map f' g' (Algebra.TensorProduct.map f g t) =
      Algebra.TensorProduct.map (f'.comp f) (g'.comp g) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]
end GlobalTheory.CompanionTheory.HopfC
