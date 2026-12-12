-- Prove2me | Theorems.hex_28.hex_32.Thm_MindUploadingTheory_maximal_policy_preserves_learning_histories
-- name    : MindUploadingTheory.maximal_policy_preserves_learning_histories
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:59:11.945272+00:00
-- url     : https://prove2.me/theorems/28324460-1b21-557f-b947-76e02f8a2f67
-- title:
--   The maximal permission policy preserves complete legitimate learning
-- statement:
--   Starting with an allowed value, every finite guarded input history remains in K. More strongly, every history that is legitimate along the original adopted update process has exactly the original final belief-and-value state, not merely an allowed final value. Thus the policy's safety guarantee is accompanied by preservation of the specified learning response.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C24. Explicit observation-class safety model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_43.hex_a0.Def_MUT_MaximalFaithfulUpdates

namespace MindUploadingTheory

theorem maximal_policy_preserves_learning_histories {B V A O : Type}
    (G : (B × V) → A → B × V) (observe : (B × V) → A → O)
    (K : Set V) (legitimate : (B × V) → A → Prop)
    (hcompat : ∀ state action, state.2 ∈ K → legitimate state action →
      ∀ other otherAction, other.2 ∈ K →
        observe other otherAction = observe state action →
        (G other otherAction).2 ∈ K)
    (state : B × V) (hstate : state.2 ∈ K) :
    (∀ actions,
      (mutGuardedValueRun G observe (mutSafeAudit G observe K) state actions).2 ∈ K) ∧
    (∀ actions, MUTLegitimateHistory G legitimate state actions →
      mutGuardedValueRun G observe (mutSafeAudit G observe K) state actions =
        actions.foldl G state) := by sorry

end MindUploadingTheory
