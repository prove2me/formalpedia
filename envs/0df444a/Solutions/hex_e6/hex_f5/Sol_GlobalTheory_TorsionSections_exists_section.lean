-- Prove2me | solution 1 for GlobalTheory.TorsionSections.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:51:31.659072+00:00
-- url     : https://prove2.me/submissions/3e2bd9e7-6c4e-498d-b3db-952261676e21

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_f4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelCoverField
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Theorems.hex_b8.hex_68.Thm_GlobalTheory_FinEt_isIso_iff_bijective_over_algClosed
import Theorems.hex_ee.hex_75.Thm_GlobalTheory_LevCover_exists_sub
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.TorsionSections
open GlobalTheory.LevCover
variable {S : Scheme.{0}}
namespace GlobalTheory.TorsionSections
theorem _root_.solution {Z : Over S} [IsFinite Z.hom] [Etale Z.hom] {P : ∀ T : Over S, (T ⟶ Z) → Prop}
    (hP : ClopenCond Z P)
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ S), ∃! z : Over.mk x ⟶ Z, P _ z) :
    ∃ σ : 𝟙_ (Over S) ⟶ Z, ∀ (T : Over S) (z : T ⟶ Z), P T z ↔ z = toUnit T ≫ σ := by
  obtain ⟨U, hU, HU⟩ := hP
  obtain ⟨V, i, h1, h2, h3, Hi⟩ := exists_sub U hU
  have : IsFinite (𝟙_ (Over S)).hom := inferInstanceAs (IsFinite (𝟙 S))
  have : Etale (𝟙_ (Over S)).hom := inferInstanceAs (Etale (𝟙 S))
  have : IsIso (toUnit V) := by
    refine (FinEt.isIso_iff_bijective_over_algClosed _).2 fun k _ _ x => ?_
    obtain ⟨z, hz, hu⟩ := h k x
    obtain ⟨v, -⟩ := (Hi _ z).1 ((HU _ z).1 hz)
    refine ⟨fun v₁ v₂ _ => (cancel_mono i).1 ?_, fun y => ⟨v, toUnit_unique _ _⟩⟩
    exact (hu _ ((HU _ _).2 ((Hi _ _).2 ⟨v₁, rfl⟩))).trans (hu _ ((HU _ _).2 ((Hi _ _).2 ⟨v₂, rfl⟩))).symm
  refine ⟨inv (toUnit V) ≫ i, fun T z => ?_⟩
  rw [HU, Hi]
  refine ⟨?_, fun e => ⟨toUnit T ≫ inv (toUnit V), by rw [e, Category.assoc]⟩⟩
  rintro ⟨v, rfl⟩
  rw [toUnit_unique (toUnit T) (v ≫ toUnit V), Category.assoc, IsIso.hom_inv_id_assoc]
end GlobalTheory.TorsionSections
