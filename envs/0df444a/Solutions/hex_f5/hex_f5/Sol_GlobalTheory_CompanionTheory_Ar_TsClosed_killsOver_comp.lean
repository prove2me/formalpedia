-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsClosed.killsOver_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:40.891685+00:00
-- url     : https://prove2.me/submissions/7b00059b-949c-4c30-a4c1-8d1eab8d674c

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_41.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotientStatement
import Definitions.hex_d3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverSquareZeroLiftStatement
import Definitions.hex_c3.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverOfAdicCompletionStatement
import Definitions.hex_ec.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusInjectiveLieMap
import Theorems.hex_10.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_TsClosed_spMap_comp_eq
import Theorems.hex_87.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_TsClosed_exists_transport
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsClosed
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.TsClosed
theorem _root_.solution (u : splitTorus S X ⟶ G) (Y : AddSubgroup X) {B B' : Type} [CommRing B] [CommRing B']
    (b : Sp B ⟶ S) (c : B →+* B') (h : KillsOver u Y b) : KillsOver u Y (spMap c ≫ b) := by
  intro A _ g t ht
  have e : spMap g ≫ spMap c ≫ b = spMap (g.comp c) ≫ b := by
    rw [← Category.assoc, spMap_comp_eq]
  obtain ⟨t', h1, h2⟩ := exists_transport u e t
  exact h2 (h A (g.comp c) t' fun y hy => by rw [h1]; exact ht y hy)
end GlobalTheory.CompanionTheory.Ar.TsClosed
