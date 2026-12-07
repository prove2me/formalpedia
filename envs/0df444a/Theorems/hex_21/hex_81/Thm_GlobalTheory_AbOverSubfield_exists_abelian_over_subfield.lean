-- Prove2me | Theorems.hex_21.hex_81.Thm_GlobalTheory_AbOverSubfield_exists_abelian_over_subfield
-- name    : GlobalTheory.AbOverSubfield.exists_abelian_over_subfield
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:13:08.431863+00:00
-- url     : https://prove2.me/theorems/21817652-6922-52d7-b5ff-b059014f98ee
-- title:
--   Ab Over Subfield: exists abelian over subfield
-- statement:
--   The Ab Over Subfield construction uses the exists abelian over subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAbelianOverSubfield.lean#L62-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAbelianOverSubfield.lean#L62-L157

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_cb.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_a1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianTotallyRealExtPrescribedCompletionStatement
import Definitions.hex_bf.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianOverSubfield
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
open GlobalTheory GlobalTheory.AbOverSubfield

theorem GlobalTheory.AbOverSubfield.exists_abelian_over_subfield : ∀ (Ω : Type) [Field Ω] (F : Type) [Field F] [NumberField F] [Algebra F Ω] [IsAlgClosure F Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)) (h : IsPlaceOver A v) (T : Finset (HeightOneSpectrum (𝓞 F))), v ∉ T → ∀ F₁ : IntermediateField F Ω, FiniteDimensional F F₁ → (∀ φ : F₁ →+* ℂ, ComplexEmbedding.IsReal φ) → ∀ V : Subgroup (G F Ω), IsOpen (V : Set (G F Ω)) → ⁅Dec (F := F) A ⊓ F₁.fixingSubgroup, Dec (F := F) A ⊓ F₁.fixingSubgroup⁆ ≤ V → ∃ F₂ : IntermediateField F Ω, F₁ ≤ F₂ ∧ FiniteDimensional F F₂ ∧ ⁅F₁.fixingSubgroup, F₁.fixingSubgroup⁆ ≤ F₂.fixingSubgroup ∧ (∀ φ : F₂ →+* ℂ, ComplexEmbedding.IsReal φ) ∧ Dec (F := F) A ⊓ F₂.fixingSubgroup ≤ V ∧ ∀ u ∈ T, ∀ A' : ValuationSubring Ω, IsPlaceOver A' u → Dec (F := F) A' ⊓ F₁.fixingSubgroup ≤ F₂.fixingSubgroup := by sorry
