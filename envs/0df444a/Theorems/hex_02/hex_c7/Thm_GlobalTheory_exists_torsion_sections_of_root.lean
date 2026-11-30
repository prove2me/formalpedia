-- Prove2me | Theorems.hex_02.hex_c7.Thm_GlobalTheory_exists_torsion_sections_of_root
-- name    : GlobalTheory.exists_torsion_sections_of_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:33:47.740115+00:00
-- url     : https://prove2.me/theorems/02c79c22-b547-5a5a-92f3-e28a6b52b906
-- title:
--   Global Theory: exists torsion sections of root
-- statement:
--   The Global Theory construction uses the exists torsion sections of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTorsionSectionsOfRoot.lean#L266-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTorsionSectionsOfRoot.lean#L266-L289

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
open GlobalTheory
open LevCover TorsionSections

theorem GlobalTheory.exists_torsion_sections_of_root : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B F : Type) [CommRing B] [Field F] (b : Base l B) (S : Scheme.{0}) (s : S ⟶ Sp B) (sF : S ⟶ Sp F) (o : Obj D l b s) (z : F), IsReduced S → IsLocallyNoetherian S → IsPrimitiveRoot z l.M → ∃ (I : Type) (_ : Finite I) (σ : I → (𝟙_ (Over S) ⟶ o.t.G)), (∀ i, σ i ^ l.M = 1) ∧ (∀ (k : Type) [Field k] [IsAlgClosed k] (u : Sp k ⟶ S) (y : Over.mk u ⟶ o.t.G), y ^ l.M = 1 → ∃ i, y.left = u ≫ (σ i).left) ∧ ∀ (r : S ⟶ S) (ν : SABMap o.t o.t r), r ≫ sF = sF → (∀ x, (o.eta x).left ≫ ν.φ = r ≫ (o.eta x).left) → ∀ i, (σ i).left ≫ ν.φ = r ≫ (σ i).left := by sorry
