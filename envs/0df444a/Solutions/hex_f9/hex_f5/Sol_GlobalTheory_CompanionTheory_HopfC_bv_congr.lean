-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.bv_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:42:46.071543+00:00
-- url     : https://prove2.me/submissions/66388286-d7cb-403f-bc37-c8164a98f3e9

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
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution {N p q : ℕ} {ρ₁ ρ₁' : Fin (N + 1) →o Fin (p + 1)} {ρ₂ ρ₂' : Fin (N + 1) →o Fin (q + 1)}
    (h₁ : ∀ i, ρ₁ i = ρ₁' i) (h₂ : ∀ i, ρ₂ i = ρ₂' i) (w : Cn (box F) N) : bv F ρ₁ ρ₂ w = bv F ρ₁' ρ₂' w := by
  rw [show ρ₁ = ρ₁' from OrderHom.ext _ _ (funext h₁), show ρ₂ = ρ₂' from OrderHom.ext _ _ (funext h₂)]
end GlobalTheory.CompanionTheory.HopfC
