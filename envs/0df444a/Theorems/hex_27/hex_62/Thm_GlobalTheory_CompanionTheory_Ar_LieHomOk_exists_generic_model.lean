-- Prove2me | Theorems.hex_27.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_LieHomOk_exists_generic_model
-- name    : GlobalTheory.CompanionTheory.Ar.LieHomOk.exists_generic_model
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:32:07.829428+00:00
-- url     : https://prove2.me/theorems/276280ae-1d0e-5ea3-8e4c-6fac594b51ab
-- title:
--   Lie Hom Ok: exists generic model
-- statement:
--   The Lie Hom Ok construction uses the exists generic model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianHomLieExtends.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianHomLieExtends.lean#L25-L41

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_3a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinear
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_65.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorExtendsDvrStatement
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_63.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianHomLieExtends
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieHomOk

theorem GlobalTheory.CompanionTheory.Ar.LieHomOk.exists_generic_model {O K : Type} [CommRing O] [Field K] (c : O →+* K) (G : Over (Sp O)) [GrpObj G]
    [IsCommMonObj G] (GK : Over (Sp K)) [GrpObj GK] (φ : GK.left ⟶ G.left)
    (h : IsGrpPullback GK G (spMap c) φ) {E : Type} [AddCommGroup E] [Module O E]
    (M : LieModel G (𝟙 _) E) :
    ∃ (EK : Type) (_ : AddCommGroup EK) (_ : Module K EK) (MK : LieModel GK (𝟙 _) EK)
      (N : LieModel G (spMap c ≫ 𝟙 _) EK) (j : E →ₛₗ[c] EK),
      (∀ x, (MK.pt x).left ≫ φ = (N.pt x).left) ∧ ∀ e, M.Lifts c (𝟙 G.left) e (N.pt (j e)) := by sorry
