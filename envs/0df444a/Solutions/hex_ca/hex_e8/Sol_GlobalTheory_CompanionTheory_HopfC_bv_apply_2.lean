-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HopfC.bv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:39:38.902314+00:00
-- url     : https://prove2.me/submissions/7c05359c-9d9f-45cf-9269-598db055c1da

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}
theorem solution {N p q : ℕ} (ρ₁ : Fin (N + 1) →o Fin (p + 1)) (ρ₂ : Fin (N + 1) →o Fin (q + 1)) (w : Cn (box F) N)
    (a : Fin (p + 1) ⥤ C) (b : Fin (q + 1) ⥤ C) :
    bv F ρ₁ ρ₂ w a b = Algebra.TensorProduct.map (mp F (a.map (homOfLE (Fin.le_last (ρ₁ (Fin.last N))))))
      (mp F (b.map (homOfLE (Fin.le_last (ρ₂ (Fin.last N)))))) (w (bichain ρ₁ ρ₂ a b)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Algebra.TensorProduct.map; try unfold a.map; try unfold Fin.le_last; first | rfl | simp_all | ring | omega | grind | aesop)
