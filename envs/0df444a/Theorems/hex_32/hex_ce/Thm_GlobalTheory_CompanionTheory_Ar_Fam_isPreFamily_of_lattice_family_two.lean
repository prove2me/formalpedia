-- Prove2me | Theorems.hex_32.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Fam_isPreFamily_of_lattice_family_two
-- name    : GlobalTheory.CompanionTheory.Ar.Fam.isPreFamily_of_lattice_family_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:17:17.84485+00:00
-- url     : https://prove2.me/theorems/32ce493d-d93d-546a-aeb8-35a6eb970f8e
-- title:
--   Fam: is Pre Family of lattice family two
-- statement:
--   The Fam construction uses the is Pre Family of lattice family two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsPreFamilyOfLatticeFamilyTwo.lean#L135-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsPreFamilyOfLatticeFamilyTwo.lean#L135-L146

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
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
omit [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.Fam.isPreFamily_of_lattice_family_two (x : (Σ k, J k) → Ω) (p : ℕ) (w : O)
    (σ : Sg → ZMod 2 →+* IsLocalRing.ResidueField O) (φ : Equiv.Perm Sg)
    (D : (∀ k, J k) → LieLatticeData Ω (ZMod 2) n Sg r s) (h : IsLatticeFamily O x p w (fun _ a => (a.val : O)) φ D) :
    IsPreFamily O x p w σ φ D := by sorry
