-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fam.coordLat_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:49:13.297718+00:00
-- url     : https://prove2.me/submissions/3eb8a09e-4f4f-4cdb-9314-65ea1a3d8c95

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Fam_mem_coordLat_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.Num
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg)
noncomputable section
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {V : Type} [AddCommGroup V] [Module Ω V]
open GlobalTheory.CompanionTheory.Ar.Fam
omit [IsDomain O] [IsDiscreteValuationRing O] [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Fam
theorem _root_.solution (y : (Σ k, J k) → Ω) {L L' : Lat ξ V} (h : ∀ q, L q ≤ L' q) {m : ℕ} (b : Fin m → V)
    (c : ∀ k, J k) : coordLat O y L b c ≤ coordLat O y L' b c := fun a ha =>
  (mem_coordLat_iff O y L' b c a).2 fun q h1 h2 => h q ((mem_coordLat_iff O y L b c a).1 ha q h1 h2)
end GlobalTheory.CompanionTheory.Ar.Fam
