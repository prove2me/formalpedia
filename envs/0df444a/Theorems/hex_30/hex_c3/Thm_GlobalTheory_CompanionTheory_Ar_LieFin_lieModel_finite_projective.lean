-- Prove2me | Theorems.hex_30.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_lieModel_finite_projective
-- name    : GlobalTheory.CompanionTheory.Ar.LieFin.lieModel_finite_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:29:02.914135+00:00
-- url     : https://prove2.me/theorems/30c3de76-4e02-5f33-bf27-1f4790d0f48a
-- title:
--   Lie Fin: lie Model finite projective
-- statement:
--   The Lie Fin construction uses the lie Model finite projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteProjectiveBis.lean#L333-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteProjectiveBis.lean#L333-L339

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

theorem GlobalTheory.CompanionTheory.Ar.LieFin.lieModel_finite_projective :
    ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (R : Type) [CommRing R] (x : Sp R ⟶ S) (J : Type) [Finite J] (f : J → R),
      Ideal.span (Set.range f) = ⊤ → (∀ i, LieChart G x (f i)) →
      ∀ (E : Type) [AddCommGroup E] [Module R E] (M : LieModel G x E), Module.Finite R E ∧ Module.Projective R E := by sorry
