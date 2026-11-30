-- Prove2me | solution 1 for GlobalTheory.SS.ProjLinePlaces.frobG_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:47.723421+00:00
-- url     : https://prove2.me/submissions/7f4dd859-efa0-4494-b0c3-3f6af6b5ed04

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ProjLinePlaces
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw IsDedekindDomain Polynomial WithZero
open scoped Classical
variable (k : Type) [Field k]
namespace GlobalTheory.SS.ProjLinePlaces
theorem _root_.solution {k : Type} [Field k] (G : Over (Sp k)) [GrpObj G] (q : ℕ) :
    FrobG G 1 q ↔ ∀ U : G.left.Opens, IsAffineOpen U → ∀ f : Γ(G.left, U), ∃ m, 1 ≤ m ∧ f = f ^ (q ^ m) := by
  have key : ∀ (m : ℕ) (U : G.left.Opens) (f g : Γ(G.left, U)),
      (∃ h : U = (show G ⟶ G from (1 : End G) ^ m).left ⁻¹ᵁ U,
        ((show G ⟶ G from (1 : End G) ^ m).left.appLE U U h.le).hom f = g) ↔ f = g := by
    intro m U f g
    generalize hF : (1 : End G) ^ m = F
    rw [one_pow] at hF
    subst hF
    have e : ∀ h, ((show G ⟶ G from (1 : End G)).left.appLE U U h).hom f = f := fun h => by
      change ((𝟙 G.left : G.left ⟶ G.left).appLE U U h).hom f = f
      simp [Scheme.Hom.appLE]
      exact rs_self h f
    exact ⟨fun ⟨h, h'⟩ => (e _).symm.trans h', fun h => ⟨rfl, (e _).trans h⟩⟩
  simp only [FrobG, key]
  exact and_iff_right (inferInstanceAs (IsMonHom (𝟙 G)))
end GlobalTheory.SS.ProjLinePlaces
