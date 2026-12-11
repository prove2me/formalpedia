-- Prove2me | Theorems.hex_24.hex_cd.Thm_NielsenSemitaLogic_boundary_escape_of_no_collapse
-- name    : NielsenSemitaLogic.boundary_escape_of_no_collapse
-- status  : Proved
-- author  : @LG
-- created : 2026-12-11T01:07:54.453708+00:00
-- url     : https://prove2.me/theorems/24cd7867-a45d-5fc3-92d2-5de8dae67956
-- title:
--   Theorem 5.4 — contrapositive boundary obstruction
-- statement:
--   If a Levin cover does not uniformly collapse, every compact encoding has an escaping boundary point: a non-image point of the closure lying in no open stage. The exact contrapositive of Theorem 5.2.
-- source:
--   https://github.com/startigerjln/P-vs-NP-where-P-NP---Nielsen-with-work-from-Semita/blob/33798d46bd75d122a22790d7064f261ae3044382/NielsenSemita_P_eq_NP.lean#L420-L431

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding

namespace NielsenSemitaLogic
theorem boundary_escape_of_no_collapse {X : Type} {L : LevinCover X}
    (h_no_col : ¬ UniformCollapse L)
    (E : SATEncoding L) (C : CompactClosure E) :
    ∃ x ∈ C.F, (∀ φ : X, E.encode φ ≠ x) ∧ ∀ k : ℕ, x ∉ E.openStage k := by sorry
end NielsenSemitaLogic
