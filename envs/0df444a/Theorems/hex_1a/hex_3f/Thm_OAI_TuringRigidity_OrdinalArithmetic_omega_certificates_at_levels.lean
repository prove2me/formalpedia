-- Prove2me | Theorems.hex_1a.hex_3f.Thm_OAI_TuringRigidity_OrdinalArithmetic_omega_certificates_at_levels
-- name    : OAI.TuringRigidity.OrdinalArithmetic.omega_certificates_at_levels
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T00:49:05.079805+00:00
-- url     : https://prove2.me/theorems/1a3f4bf8-8e93-4eaa-ab51-b51c7ac35356
-- title:
--   OAI.TuringRigidity.OrdinalArithmetic.omega_certificates_at_levels: intermediate lemma from OpenAI, Rigidity of the Turing degrees (result family 241)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.TuringRigidity.ManuscriptMain.rigidity`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Rigidity of the Turing degrees (result family 241)*, OpenAI Math Release, September 24, 2026, result family 241, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.TuringRigidity.OrdinalArithmetic.omega_certificates_at_levels` of [lean/OAI/Computability/DegreeRigidity/Constructibility/RelativeOmegaLevels.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/DegreeRigidity/Constructibility/RelativeOmegaLevels.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.TuringRigidity.OrdinalArithmetic`, with `open TransitiveNameModel BoundedSetTheory RelationCollapse ElementaryModel RelativeConstructible`, `open BoundedDefinability SetModelFunctions SentenceCoding`):
--
--   ```lean
--   theorem omega_certificates_at_levels (M : ZFSet.{u}) (hM : Transitive M) (hT : SourceT M)
--       (a : Ordinal.{u}) (ha : a.toZFSet ∈ M) :
--       ∃ γ : Ordinal.{u}, γ.toZFSet ∈ M ∧ ∀ δ : Ordinal.{u}, γ ≤ δ →
--         a.toZFSet ∈ level (groundReals M) δ ∧
--         (Ordinal.omega0 ^ a).toZFSet ∈ level (groundReals M) δ ∧
--         OmegaPowerCertificates (level (groundReals M) δ) a.toZFSet ∧
--         ∀ z ∈ level (groundReals M) δ,
--           omegaPowerSentence.Sat (level (groundReals M) δ : Set ZFSet)
--             (cons z (fun _ => a.toZFSet)) ↔ z = (Ordinal.omega0 ^ a).toZFSet
--   ```
--
--   **Definitions.** The statement is written with `OAI.TuringRigidity.BoundedSetTheory.cons` and `OAI.TuringRigidity.TransitiveNameModel.Transitive` (definitions bundle `OAIQ064A000` of this split); `OAI.TuringRigidity.OrdinalArithmetic.OmegaPowerCertificates` and `OAI.TuringRigidity.RelativeConstructible.groundReals` (definitions bundle `OAIQ064A001` of this split); `OAI.TuringRigidity.BoundedSetTheory.SourceT` and `OAI.TuringRigidity.ElementaryModel.SentenceForm.Sat` (definitions bundle `OAIQ064A002` of this split); `OAI.TuringRigidity.RelativeConstructible.level` (definitions bundle `OAIQ064A007` of this split); `OAI.TuringRigidity.OrdinalArithmetic.omegaPowerSentence` (definitions bundle `OAIQ064A008` of this split).
--
--   **Used by.** The proof of `OAI.TuringRigidity.OrdinalCoding.vectorCode_certificates_at_levels` of this split imports it.
-- source:
--   OpenAI, Rigidity of the Turing degrees (result family 241), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 241; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Rigidity-of-the-Turing-degrees-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/DegreeRigidity/Constructibility/RelativeOmegaLevels.lean (declaration OAI.TuringRigidity.OrdinalArithmetic.omega_certificates_at_levels)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_a5.hex_49.Def_OAIQ064A008

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.OrdinalArithmetic
open TransitiveNameModel BoundedSetTheory RelationCollapse ElementaryModel RelativeConstructible
open BoundedDefinability SetModelFunctions SentenceCoding
universe u

theorem omega_certificates_at_levels (M : ZFSet.{u}) (hM : Transitive M) (hT : SourceT M)
    (a : Ordinal.{u}) (ha : a.toZFSet ∈ M) :
    ∃ γ : Ordinal.{u}, γ.toZFSet ∈ M ∧ ∀ δ : Ordinal.{u}, γ ≤ δ →
      a.toZFSet ∈ level (groundReals M) δ ∧
      (Ordinal.omega0 ^ a).toZFSet ∈ level (groundReals M) δ ∧
      OmegaPowerCertificates (level (groundReals M) δ) a.toZFSet ∧
      ∀ z ∈ level (groundReals M) δ,
        omegaPowerSentence.Sat (level (groundReals M) δ : Set ZFSet)
          (cons z (fun _ => a.toZFSet)) ↔ z = (Ordinal.omega0 ^ a).toZFSet := by
  sorry

end TuringRigidity.OrdinalArithmetic

end OAI
end
