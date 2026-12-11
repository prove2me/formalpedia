-- Prove2me | Theorems.hex_26.hex_e2.Thm_HigherDimSparseRulers_d4_quadcubic_beats_c2_sq_and_face4
-- name    : HigherDimSparseRulers.d4_quadcubic_beats_c2_sq_and_face4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:38:44.280282+00:00
-- url     : https://prove2.me/theorems/26e28efe-b64b-5927-b91a-d1e39d9672a3
-- title:
--   D4 quadcubic beats c2 sq and face4: Certified 4D pure quadcubic Bernstein bound (`c_4 < 5.457124`) strictly beats
-- statement:
--   Certified 4D pure quadcubic Bernstein bound (`c_4 < 5.457124`) strictly beats
--   BOTH our best 2D×2D tensor product `(2.352354)^2 = 5.533569...` AND the closed-form
--   face-corner ceiling `4√2 = 5.656854...`: zero axioms, pure kernel `decide`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.d4_quadcubic_beats_c2_sq_and_face4` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L440-L446

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.d4_quadcubic_beats_c2_sq_and_face4 :
    (5457124 : Nat) * 1000000 < (2352354 : Nat) * 2352354 ∧
    (5457124 : Nat) ^ 2 < 32 * (1000000 : Nat) ^ 2 := by sorry
