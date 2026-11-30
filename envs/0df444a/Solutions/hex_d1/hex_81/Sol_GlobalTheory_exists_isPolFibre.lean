-- Prove2me | solution 1 for GlobalTheory.exists_isPolFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:02:15.941773+00:00
-- url     : https://prove2.me/submissions/f86cf417-10d4-40a8-b590-9a26cd8c8be0

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory
theorem _root_.solution (hB : Out.PolBaseChangeSt) (f : R →+* R') (P : Out.PolAV (Sp R)) :
    ∃ P' φ, IsPolFibre f P P' φ := by
  obtain ⟨P', φ, hφ, hg, hm, t⟩ := hB _ _ (spMap f) P
  refine ⟨P', φ, hg, ⟨hφ, fun T x y x₀ y₀ hx hy => ?_⟩, t⟩
  have ex : x₀ = Out.toBase hφ.w x := Over.OverMorphism.ext hx
  have ey : y₀ = Out.toBase hφ.w y := Over.OverMorphism.ext hy
  rw [ex, ey, ← hm]
  rfl
end GlobalTheory
