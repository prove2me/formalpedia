-- Prove2me | Theorems.hex_07.hex_f9.Thm_GlobalTheory_IntTerm_defectAt_iff
-- name    : GlobalTheory.IntTerm.defectAt_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:17:20.671832+00:00
-- url     : https://prove2.me/theorems/07f99278-4e4a-5c87-aff7-678e3036558f
-- title:
--   Int Term: defect At iff
-- statement:
--   The Int Term construction uses the defect At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L210-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L210-L219

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}

theorem GlobalTheory.IntTerm.defectAt_iff (F : Type) [Field F] [Algebra F E] (p : HeightOneSpectrum (𝓞 F)) :
    DefectAt F M Λ p ↔ ∃ x ∈ Λ, x ∈ Submodule.span E (M : Set (Fin n → E)) ∧
      ∀ a : 𝓞 F, a ∉ p.asIdeal → algebraMap (𝓞 F) (𝓞 E) a • x ∉ M := by sorry
