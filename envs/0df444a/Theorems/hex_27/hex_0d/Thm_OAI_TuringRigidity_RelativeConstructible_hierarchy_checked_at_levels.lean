-- Prove2me | Theorems.hex_27.hex_0d.Thm_OAI_TuringRigidity_RelativeConstructible_hierarchy_checked_at_levels
-- name    : OAI.TuringRigidity.RelativeConstructible.hierarchy_checked_at_levels
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T00:46:32.654982+00:00
-- url     : https://prove2.me/theorems/270d944b-2778-4673-9b86-418af41d364f
-- title:
--   OAI.TuringRigidity.RelativeConstructible.hierarchy_checked_at_levels: intermediate lemma from OpenAI, Rigidity of the Turing degrees (result family 241)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.TuringRigidity.ManuscriptMain.rigidity`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Rigidity of the Turing degrees (result family 241)*, OpenAI Math Release, September 24, 2026, result family 241, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.TuringRigidity.RelativeConstructible.hierarchy_checked_at_levels` of [lean/OAI/Computability/DegreeRigidity/Syntax/BoundedHierarchyCertificates.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/DegreeRigidity/Syntax/BoundedHierarchyCertificates.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.TuringRigidity.RelativeConstructible`, with `open ElementaryModel BoundedSetTheory TransitiveNameModel SentenceCoding`, `open BoundedDefinability SetModelFunctions`):
--
--   ```lean
--   theorem hierarchy_checked_at_levels (M s d r f : ZFSet.{u})
--       (hM : Transitive M) (hT : SourceT M)
--       (hs : s ∈ relativeModel M (groundReals M))
--       (hd : d ∈ relativeModel M (groundReals M))
--       (hr : r ∈ relativeModel M (groundReals M))
--       (hf : f ∈ relativeModel M (groundReals M))
--       (hg : HierarchyGraph (relativeModel M (groundReals M)) s d r f) :
--       ∃ γ : Ordinal.{u}, γ.toZFSet ∈ M ∧
--         ∀ δ : Ordinal.{u}, δ.toZFSet ∈ M → γ ≤ δ →
--           s ∈ level (groundReals M) δ ∧ d ∈ level (groundReals M) δ ∧
--           r ∈ level (groundReals M) δ ∧ f ∈ level (groundReals M) δ ∧
--           ZFSet.omega ∈ level (groundReals M) δ ∧
--           ZFSet.prod ZFSet.omega ZFSet.omega ∈ level (groundReals M) δ ∧
--           (∀ p : SentenceForm, family p ∈ level (groundReals M) δ) ∧
--           (∀ p : SentenceForm, supportGraph p ∈ level (groundReals M) δ) ∧
--           CheckedHierarchyGraph (level (groundReals M) δ) ZFSet.omega
--             (ZFSet.prod ZFSet.omega ZFSet.omega) s d r f
--   ```
--
--   **Definitions.** The statement is written with `OAI.TuringRigidity.TransitiveNameModel.Transitive` (definitions bundle `OAIQ064A000` of this split); `OAI.TuringRigidity.ElementaryModel.SentenceForm` and `OAI.TuringRigidity.RelativeConstructible.groundReals` (definitions bundle `OAIQ064A001` of this split); `OAI.TuringRigidity.BoundedSetTheory.SourceT` (definitions bundle `OAIQ064A002` of this split); `OAI.TuringRigidity.RelativeConstructible.CheckedHierarchyGraph`, `OAI.TuringRigidity.RelativeConstructible.HierarchyGraph`, `OAI.TuringRigidity.RelativeConstructible.level`, `OAI.TuringRigidity.RelativeConstructible.relativeModel`, `OAI.TuringRigidity.SentenceCoding.family` and `OAI.TuringRigidity.SentenceCoding.supportGraph` (definitions bundle `OAIQ064A007` of this split).
--
--   **Used by.** The proof of `OAI.TuringRigidity.RelativeConstructible.seed_bound_stage_at_levels` of this split imports it.
-- source:
--   OpenAI, Rigidity of the Turing degrees (result family 241), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 241; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Rigidity-of-the-Turing-degrees-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/DegreeRigidity/Syntax/BoundedHierarchyCertificates.lean (declaration OAI.TuringRigidity.RelativeConstructible.hierarchy_checked_at_levels)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_43.hex_4d.Def_OAIQ064A007

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace TuringRigidity.RelativeConstructible
open ElementaryModel BoundedSetTheory TransitiveNameModel SentenceCoding
open BoundedDefinability SetModelFunctions
universe u

theorem hierarchy_checked_at_levels (M s d r f : ZFSet.{u})
    (hM : Transitive M) (hT : SourceT M)
    (hs : s ∈ relativeModel M (groundReals M))
    (hd : d ∈ relativeModel M (groundReals M))
    (hr : r ∈ relativeModel M (groundReals M))
    (hf : f ∈ relativeModel M (groundReals M))
    (hg : HierarchyGraph (relativeModel M (groundReals M)) s d r f) :
    ∃ γ : Ordinal.{u}, γ.toZFSet ∈ M ∧
      ∀ δ : Ordinal.{u}, δ.toZFSet ∈ M → γ ≤ δ →
        s ∈ level (groundReals M) δ ∧ d ∈ level (groundReals M) δ ∧
        r ∈ level (groundReals M) δ ∧ f ∈ level (groundReals M) δ ∧
        ZFSet.omega ∈ level (groundReals M) δ ∧
        ZFSet.prod ZFSet.omega ZFSet.omega ∈ level (groundReals M) δ ∧
        (∀ p : SentenceForm, family p ∈ level (groundReals M) δ) ∧
        (∀ p : SentenceForm, supportGraph p ∈ level (groundReals M) δ) ∧
        CheckedHierarchyGraph (level (groundReals M) δ) ZFSet.omega
          (ZFSet.prod ZFSet.omega ZFSet.omega) s d r f := by
  sorry

end TuringRigidity.RelativeConstructible

end OAI
end
