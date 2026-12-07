-- Prove2me | solution 1 for GlobalTheory.SectionsSpread.sep_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:55:20.08237+00:00
-- url     : https://prove2.me/submissions/c77bd62d-a866-4c9f-9996-c9411e49ba2d

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_2a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualizerSectionsClosedIdealStatement
import Definitions.hex_3b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenSectionsDistinctInFibres
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_T_equalizer_sections_closed_ideal
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SectionsSpread
namespace GlobalTheory.SectionsSpread
theorem _root_.solution (R : Type) [CommRing R] (X : Over (Sp R)) (hX : IsSeparated X.hom)
    (K : Type) [Field K] (e : R →+* K) (x y : Sp R ⟶ X.left)
    (hx : x ≫ X.hom = 𝟙 _) (hy : y ≫ X.hom = 𝟙 _) (hne : spMap e ≫ x ≠ spMap e ≫ y) :
    ∃ r : R, e r ≠ 0 ∧ ∀ (F : Type) [Field F] (ψ : R →+* F), ψ r ≠ 0 →
      spMap ψ ≫ x ≠ spMap ψ ≫ y := by
  obtain ⟨I, hI⟩ := GlobalTheory.T.equalizer_sections_closed_ideal R X hX x y hx hy
  have h1 : ¬ ∀ r ∈ I, e r = 0 := fun h => hne ((hI K e).2 h)
  push_neg at h1
  obtain ⟨r, hrI, hr⟩ := h1
  refine ⟨r, hr, fun F _ ψ hψ heq => hψ ((hI F ψ).1 heq r hrI)⟩
end GlobalTheory.SectionsSpread
