-- Prove2me | Theorems.hex_30.hex_94.Thm_MindUploadingTheory_migration_execution_preserves_abstraction
-- name    : MindUploadingTheory.migration_execution_preserves_abstraction
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:55:28.164368+00:00
-- url     : https://prove2.me/theorems/3094a37b-accb-593f-ab6f-e69391c466d2
-- title:
--   Abstraction survives arbitrary finite migration and execution histories
-- statement:
--   If each migration preserves abstraction and each ordinary update commutes with the abstract update, then every finite interleaving of migrations and ordinary updates commutes with abstraction, for all starting generations and states.
-- source:
--   MUT-C21 main target, https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.vhhkqh9qi58k#heading=h.s0je5gl104s

import Definitions.hex_a6.hex_b3.Def_MUT_VersionedExecution

namespace MindUploadingTheory

theorem migration_execution_preserves_abstraction
    {X : ℕ → Type} {Z U : Type}
    (migrate : (i : ℕ) → X i → X (i + 1))
    (update : (i : ℕ) → X i → U → X i)
    (abstractUpdate : Z → U → Z)
    (α : (i : ℕ) → X i → Z)
    (hmigrate : ∀ i x, α (i + 1) (migrate i x) = α i x)
    (hupdate : ∀ i x u,
      α i (update i x u) = abstractUpdate (α i x) u)
    (start : Sigma X) (events : List (Option U)) :
    let finish := events.foldl (versionedStep migrate update) start
    α finish.1 finish.2 =
      events.foldl (abstractStep abstractUpdate) (α start.1 start.2) := by sorry

end MindUploadingTheory
