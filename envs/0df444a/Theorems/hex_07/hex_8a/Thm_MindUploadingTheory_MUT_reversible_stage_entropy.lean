-- Prove2me | Theorems.hex_07.hex_8a.Thm_MindUploadingTheory_MUT_reversible_stage_entropy
-- name    : MindUploadingTheory.MUT_reversible_stage_entropy
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:33:34.002219+00:00
-- url     : https://prove2.me/theorems/078a2bc3-2e62-59ec-9430-9f7263514d3e
-- title:
--   B22-S2 — Reversible stages do not erase logical information
-- statement:
--   A permutation of the complete logical memory preserves its Shannon entropy. The statement includes arbitrary computation histories and records already present in that memory and does not assert zero physical dissipation.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . User-authorized conditional specification dated 2026-12-02; the restrictions and additional assumptions are stated explicitly. Source problem B22.

import Definitions.hex_f2.hex_61.Def_MUT_ThermalAccounting
open scoped BigOperators

namespace MindUploadingTheory
theorem MUT_reversible_stage_entropy {X M : Type}
    [Fintype X] [Fintype M] [DecidableEq M]
    (p : X → ℝ) (state : X → M) (e : M ≃ M) :
    MUT_entropyBits (MUT_pushLaw p (e ∘ state)) =
      MUT_entropyBits (MUT_pushLaw p state) := by sorry
end MindUploadingTheory
