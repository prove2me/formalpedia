-- Prove2me | Theorems.hex_1f.hex_80.Thm_GlobalTheory_SS_PrincIsog_exists_isogeny_of_ncard
-- name    : GlobalTheory.SS.PrincIsog.exists_isogeny_of_ncard
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:29.312108+00:00
-- url     : https://prove2.me/theorems/1f807be7-0d19-526d-a9c7-d8e703f9aee2
-- title:
--   Princ Isog: exists isogeny of ncard
-- statement:
--   The Princ Isog construction uses the exists isogeny of ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsogenyOfNcard.lean#L68-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsogenyOfNcard.lean#L68-L132

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_4b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQuotientAbelianByFinitePoints
import Definitions.hex_d5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfMemKL
import Definitions.hex_10.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RelAmpleOfFiniteEtaleIsogeny
import Definitions.hex_28.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemKLOfHom
import Definitions.hex_9c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteMulKTriv
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_04.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSymmetricVeryAmple
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionDescendsEtaleCover
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_8b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsogenyOfNcard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.PrincIsog

theorem GlobalTheory.SS.PrincIsog.exists_isogeny_of_ncard (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (g N : ℕ) :
    ∀ (A : Over (Sp k)) [GrpObj A] (L : LB A.left), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom →
      L.IsLB → Out.RelAmple A L → {x : 𝟙_ (Over (Sp k)) ⟶ A | GlobalTheory.MemKL A L x}.ncard = N →
      ∃ (B : Over (Sp k)) (_ : GrpObj B) (M : LB B.left) (i : A ⟶ B) (r : B ⟶ A) (m : ℕ),
        IsAbelianScheme B ∧ SmoothOfRelativeDimension g B.hom ∧ M.IsLB ∧ Out.RelAmple B M ∧ Out.KTriv B M ∧
          IsMonHom i ∧ IsMonHom r ∧ 1 ≤ m ∧ r ≫ i = 𝟙 _ ^ m := by sorry
