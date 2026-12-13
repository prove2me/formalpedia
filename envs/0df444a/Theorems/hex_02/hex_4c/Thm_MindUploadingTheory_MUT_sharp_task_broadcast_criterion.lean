-- Prove2me | Theorems.hex_02.hex_4c.Thm_MindUploadingTheory_MUT_sharp_task_broadcast_criterion
-- name    : MindUploadingTheory.MUT_sharp_task_broadcast_criterion
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:39:53.605104+00:00
-- url     : https://prove2.me/theorems/024c93a0-8f11-5997-b1c4-cc9f2a32fc15
-- title:
--   Task statistics can be broadcast exactly if and only if their sharp effective observables commute
-- statement:
--   For a nonempty finite family of permitted downstream experiments, if every final test is an effect and each effective input-time test is a projection, a physical channel preserving every task probability on each of its two output marginals for all input states exists exactly when those effective tests commute pairwise. The existential quantifier ranges over all finite Kraus broadcasting channels, not a preselected basis copier. Sharpness of pulled-back effects is an additional restriction and is not automatic for a general downstream channel.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B26 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . Selected specification: all input density matrices, finitely many downstream task channels, and sharp effective input observables (2026-12-02).

import Definitions.hex_e2.hex_3d.Def_MUT_TaskBroadcasting
open scoped BigOperators Matrix ComplexOrder

namespace MindUploadingTheory
theorem MUT_sharp_task_broadcast_criterion {I Q : Type}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Q] [Nonempty Q]
    (N : Q → WildeQIT.QChannel I I) (M : Q → Matrix I I ℂ)
    (hEffect : ∀ q, (M q).PosSemidef ∧ ((1 : Matrix I I ℂ) - M q).PosSemidef)
    (hSharp : ∀ q, (MUT_pullback (N q) (M q)).IsHermitian ∧
      MUT_pullback (N q) (M q) * MUT_pullback (N q) (M q) =
        MUT_pullback (N q) (M q)) :
    (∃ C : WildeQIT.QChannel I (I × I), MUT_broadcastsTasks N M C) ↔
      ∀ q r, MUT_pullback (N q) (M q) * MUT_pullback (N r) (M r) =
        MUT_pullback (N r) (M r) * MUT_pullback (N q) (M q) := by sorry
end MindUploadingTheory
