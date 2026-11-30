-- Prove2me | Theorems.hex_37.hex_e7.Thm_GlobalTheory_AbelianLocusCover_exists_torsion_cover
-- name    : GlobalTheory.AbelianLocusCover.exists_torsion_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:09:56.172595+00:00
-- url     : https://prove2.me/theorems/37e75b36-f374-5362-ada7-4d8fcce999ff
-- title:
--   Abelian Locus Cover: exists torsion cover
-- statement:
--   The Abelian Locus Cover construction uses the exists torsion cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/AbelianLocusFiniteEtale.lean#L72-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/AbelianLocusFiniteEtale.lean#L72-L94

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleAndSurjectiveOfDensePartMonoFiniteEtale
import Definitions.hex_ee.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusFiniteEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.AbelianLocusCover

theorem GlobalTheory.AbelianLocusCover.exists_torsion_cover {X S T : Scheme.{0}} (G : Over X) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G)
    (G' : Over T) [GrpObj G'] (f : S ⟶ X) (q : T ⟶ S) (φ : G'.left ⟶ G.left) (h : IsGrpPullback G' G (q ≫ f) φ)
    (hp : IsProper (pullback.snd G.hom f)) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (σ : La → (𝟙_ (Over T) ⟶ G'))
    (hσ : ∀ a c, σ (a + c) = σ a * σ c) (hσn : ∀ a, σ a ^ n = 1) :
    ∃ (Z : Scheme.{0}) (p : Z ⟶ S) (i : T ⟶ Z), IsFinite p ∧ Etale p ∧ i ≫ p = q ∧
      ∀ (W : Scheme.{0}) (y y' : W ⟶ T), y ≫ i = y' ≫ i → ∀ a, y ≫ (σ a).left ≫ φ = y' ≫ (σ a).left ≫ φ := by sorry
