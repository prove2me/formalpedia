-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.KerFF.mul_comp_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:59:55.685645+00:00
-- url     : https://prove2.me/submissions/98374c42-3817-40cc-a6eb-fa7ecf25c4d7

import Mathlib
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasChartsOfForallIsAffineOpen
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_a0.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFiniteFlat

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open GlobalTheory.CompanionTheory.Ar.GR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.KerFF
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.KerFF
theorem _root_.solution {A B T : Over (Sp R)} [GrpObj A] [GrpObj B] (u v : T ⟶ A) (l : A ⟶ B) [IsMonHom l] :
    (u * v) ≫ l = (u ≫ l) * (v ≫ l) := by
  rw [Hom.mul_def, Hom.mul_def, Category.assoc, IsMonHom.mul_hom, ← Category.assoc, lift_map]
end GlobalTheory.CompanionTheory.Ar.KerFF
