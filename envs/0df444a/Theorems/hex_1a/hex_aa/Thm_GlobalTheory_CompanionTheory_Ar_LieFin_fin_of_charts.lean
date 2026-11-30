-- Prove2me | Theorems.hex_1a.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_fin_of_charts
-- name    : GlobalTheory.CompanionTheory.Ar.LieFin.fin_of_charts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:59:23.199337+00:00
-- url     : https://prove2.me/theorems/1aaadc7d-7703-5a48-b5c3-46d742d594c8
-- title:
--   Lie Fin: fin of charts
-- statement:
--   The Lie Fin construction uses the fin of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteProjectiveBis.lean#L280-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteProjectiveBis.lean#L280-L329

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_62.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModulesStatement
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
import Definitions.hex_ff.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlueStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]

theorem GlobalTheory.CompanionTheory.Ar.LieFin.fin_of_charts {R : Type} [CommRing R] (x : Sp R ⟶ S) {J : Type} [Finite J] (f : J → R)
    (hf : Ideal.span (Set.range f) = ⊤) {E : Type} [AddCommGroup E] [Module R E]
    (P : J → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module (Localization.Away (f i)) (P i)] [∀ i, IsScalarTower R (Localization.Away (f i)) (P i)]
    [∀ i, Module.Finite (Localization.Away (f i)) (P i)] [∀ i, Module.Projective (Localization.Away (f i)) (P i)]
    (m : ∀ i (C : Type) [CommRing C] [Algebra R C], IsUnit (algebraMap R C (f i)) →
      LieModel G (spMap (algebraMap R C) ≫ x) (P i →ₗ[R] C))
    (nat : ∀ i (C C' : Type) [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C']
      (hC : IsUnit (algebraMap R C (f i))) (hC' : IsUnit (algebraMap R C' (f i))) (c : C →ₐ[R] C')
      (w : P i →ₗ[R] C),
      ((m i C' hC').pt (c.toLinearMap ∘ₗ w)).left = spMap (dualMap c.toRingHom) ≫ ((m i C hC).pt w).left)
    (M : LieModel G x E) : Module.Finite R E ∧ Module.Projective R E := by sorry
