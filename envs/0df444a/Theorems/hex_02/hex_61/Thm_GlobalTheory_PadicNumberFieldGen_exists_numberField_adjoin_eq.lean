-- Prove2me | Theorems.hex_02.hex_61.Thm_GlobalTheory_PadicNumberFieldGen_exists_numberField_adjoin_eq
-- name    : GlobalTheory.PadicNumberFieldGen.exists_numberField_adjoin_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:06:35.360001+00:00
-- url     : https://prove2.me/theorems/026139ce-1abe-4bd3-9cca-70b8f565b7d7
-- title:
--   Padic Number Field Gen: exists number Field adjoin eq
-- statement:
--   The Padic Number Field Gen construction uses the exists number Field adjoin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNumberFieldAdjoinEq.lean#L58-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNumberFieldAdjoinEq.lean#L58-L95

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_86.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumberFieldAdjoinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.PadicNumberFieldGen
open Polynomial IntermediateField

theorem GlobalTheory.PadicNumberFieldGen.exists_numberField_adjoin_eq : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)), FiniteDimensional ℚ_[l] K → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (c : F →+* PadicAlgCl l), IntermediateField.adjoin ℚ_[l] (Set.range c) = K := by sorry
