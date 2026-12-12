-- Prove2me | Theorems.hex_11.hex_34.Thm_MindUploadingTheory_maximal_faithful_update_boundary
-- name    : MindUploadingTheory.maximal_faithful_update_boundary
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:59:36.897197+00:00
-- url     : https://prove2.me/theorems/1134927b-5a1d-5ecc-b3c0-e31d69106322
-- title:
--   Necessary and sufficient compatibility, with a greatest faithful safe policy
-- statement:
--   A safe observation-based permission policy preserving all legitimate experiences exists exactly when every safe-state update sharing an audit record with a legitimate experience also stays in K. When this compatibility condition holds, the computed safe audit set is itself faithful and safe, contains every safe policy, and applies the full adopted response G to each legitimate input. If a legitimate record has an observationally indistinguishable unsafe update, no such policy exists. At least one legitimate safe-state experience is required, so the capstone does not obtain faithfulness only vacuously.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C24. Explicit observation-class safety model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_43.hex_a0.Def_MUT_MaximalFaithfulUpdates

namespace MindUploadingTheory

theorem maximal_faithful_update_boundary {B V A O : Type}
    (G : (B × V) → A → B × V) (observe : (B × V) → A → O)
    (K : Set V) (legitimate : (B × V) → A → Prop)
    (hnonempty : ∃ state action, state.2 ∈ K ∧ legitimate state action) :
    ((∃ permit : Set O,
      MUTUpdateSafe G observe K permit ∧
      MUTUpdateFaithful observe K legitimate permit) ↔
      (∀ state action, state.2 ∈ K → legitimate state action →
        ∀ other otherAction, other.2 ∈ K →
          observe other otherAction = observe state action →
          (G other otherAction).2 ∈ K)) ∧
    ((∀ state action, state.2 ∈ K → legitimate state action →
        ∀ other otherAction, other.2 ∈ K →
          observe other otherAction = observe state action →
          (G other otherAction).2 ∈ K) →
      MUTUpdateSafe G observe K (mutSafeAudit G observe K) ∧
      MUTUpdateFaithful observe K legitimate (mutSafeAudit G observe K) ∧
      (∀ permit, MUTUpdateSafe G observe K permit →
        permit ⊆ mutSafeAudit G observe K) ∧
      (∀ state action, state.2 ∈ K → legitimate state action →
        mutGuardedValueUpdate G observe (mutSafeAudit G observe K) state action =
          G state action)) := by sorry

end MindUploadingTheory
