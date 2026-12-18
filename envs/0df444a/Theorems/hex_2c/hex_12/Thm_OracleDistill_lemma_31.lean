-- Prove2me | Theorems.hex_2c.hex_12.Thm_OracleDistill_lemma_31
-- name    : OracleDistill.lemma_31
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:31.763714+00:00
-- url     : https://prove2.me/theorems/2c12479c-a2d6-5b76-bf29-72e7ae542273
-- title:
--   Lemma 31 — reproducing-kernel bound on the central window
-- statement:
--   (Reproducing-kernel bound on the window; arXiv:2609.31596v1, Lemma 31, p. 74). For all `w ∈ W`, `κ_{2r}(w) ≤ (n + 1)^{2/3} 2^{n(2I(β)/3 + 2α)}` (E24). (`r = ⌊αn⌋`, `α > 0`, `β ∈ (0, 1/2)`.)
--
--   Differences from the source: none.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 31, p. 74

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 31** (Reproducing-kernel bound on the window; arXiv:2609.31596v1, Lemma 31, p. 74). For all
`w ∈ W`, `κ_{2r}(w) ≤ (n + 1)^{2/3} 2^{n(2I(β)/3 + 2α)}` (E24). (`r = ⌊αn⌋`, `α > 0`,
`β ∈ (0, 1/2)`.) -/
theorem lemma_31 (n : ℕ) (α β : ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (w : ℕ)
    (hw : InWindow n β w) :
    kappa n (2 * Nat.floor (α * n)) w ≤
      ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) * (2 * Ibeta β / 3 + 2 * α)) := by sorry

end OracleDistill
