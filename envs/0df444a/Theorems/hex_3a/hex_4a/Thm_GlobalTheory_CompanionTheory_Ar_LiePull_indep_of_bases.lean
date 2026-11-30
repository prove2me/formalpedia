-- Prove2me | Theorems.hex_3a.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_indep_of_bases
-- name    : GlobalTheory.CompanionTheory.Ar.LiePull.indep_of_bases
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:59:19.078783+00:00
-- url     : https://prove2.me/theorems/3a4ac77a-397f-449d-a4ca-082b8d9ffebd
-- title:
--   Lie Pull: indep of bases
-- statement:
--   The Lie Pull construction uses the indep of bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeDominantCompat.lean#L226-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeDominantCompat.lean#L226-L238

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_3d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOverLocalRingStatement
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LiePull
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {f : X' ⟶ X}
  {i : Ω →+* Ω'} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {φ : G'.left ⟶ G.left}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']
  {M : LieModel G ξ V} {M' : LieModel G' ξ' V'} {j : V →+ V'}
  {A A' : Type} [CommRing A] [CommRing A'] {g : A →+* Ω} {g' : A' →+* Ω'} {ρ : A →+* A'}
  {x : Sp A ⟶ X} {x' : Sp A' ⟶ X'}

theorem GlobalTheory.CompanionTheory.Ar.LiePull.indep_of_bases {F : Type} [AddCommGroup F] [Module Ω' F] {m : ℕ} (b₁ : Module.Basis (Fin m) Ω V) (j : V →+ F)
    (hall : ∀ (m : ℕ) (B : Module.Basis (Fin m) Ω V), LinearIndependent Ω' fun k => j (B k))
    {n : ℕ} (b : Fin n → V) (hb : LinearIndependent Ω b) : LinearIndependent Ω' fun k => j (b k) := by sorry
