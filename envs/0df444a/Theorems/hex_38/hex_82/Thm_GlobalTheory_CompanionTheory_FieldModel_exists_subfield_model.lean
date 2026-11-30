-- Prove2me | Theorems.hex_38.hex_82.Thm_GlobalTheory_CompanionTheory_FieldModel_exists_subfield_model
-- name    : GlobalTheory.CompanionTheory.FieldModel.exists_subfield_model
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:01:07.095991+00:00
-- url     : https://prove2.me/theorems/38829914-970d-44f9-91a8-6f61c10e9cc4
-- title:
--   Field Model: exists subfield model
-- statement:
--   The Field Model construction uses the exists subfield model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSubfieldModel.lean#L6-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSubfieldModel.lean#L6-L20

import Definitions.hex_43.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GelfandSpectralNormalisation_NormalisedInvariants_PTConclAt
import Definitions.hex_e4.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSubfieldModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.PoitouTateConclusion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FieldModel

theorem GlobalTheory.CompanionTheory.FieldModel.exists_subfield_model : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω], ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (_ : IsAlgClosure K (AlgebraicClosure ℚ)) (e : F ≃+* K) (E : Ω ≃+* (AlgebraicClosure ℚ)), ∀ x : F, E (algebraMap F Ω x) = algebraMap K (AlgebraicClosure ℚ) (e x) := by sorry
