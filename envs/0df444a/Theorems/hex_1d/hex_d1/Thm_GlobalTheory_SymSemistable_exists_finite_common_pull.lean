-- Prove2me | Theorems.hex_1d.hex_d1.Thm_GlobalTheory_SymSemistable_exists_finite_common_pull
-- name    : GlobalTheory.SymSemistable.exists_finite_common_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:04:15.439285+00:00
-- url     : https://prove2.me/theorems/1dd1e248-948b-5492-9817-a9164d2f2dcc
-- title:
--   Sym Semistable: exists finite common pull
-- statement:
--   The Sym Semistable construction uses the exists finite common pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PotentialSemiAbelianModelOfSymmetryHyp.lean#L49-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PotentialSemiAbelianModelOfSymmetryHyp.lean#L49-L80

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_99.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLocalizationOfLeClosure
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Definitions.hex_24.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProperSemiAbelianFamilyStatement
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomPairDescendsToFinite
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_b5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelOfProperBase
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_25.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PotentialSemiAbelianModelOfSymmetryHyp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.SymSemistable

theorem GlobalTheory.SymSemistable.exists_finite_common_pull {K Ω Ω₀ : Type} [Field K] [Field Ω] [Field Ω₀] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (K₁ : IntermediateField K Ω) [FiniteDimensional K K₁] (j : Ω₀ →+* Ω)
    (hj : ∀ x, j x ∈ K₁) (A : Over (Sp K)) (B : Over (Sp Ω₀)) (C : Over (Sp Ω)) [GrpObj A] [GrpObj B] [GrpObj C]
    (hA : IsAbelianScheme A) (hB : IsAbelianScheme B) {α : C.left ⟶ A.left} {β : C.left ⟶ B.left}
    (hα : IsGrpPullback C A (spMap (algebraMap K Ω)) α) (hβ : IsGrpPullback C B (spMap j) β) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (j' : Ω₀ →+* L)
      (ψ : ((Over.pullback (spMap (algebraMap K L))).obj A).left ⟶ B.left),
      IsGrpPullback ((Over.pullback (spMap (algebraMap K L))).obj A) B (spMap j') ψ := by sorry
