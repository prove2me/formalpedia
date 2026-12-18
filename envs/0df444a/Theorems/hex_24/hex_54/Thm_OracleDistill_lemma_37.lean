-- Prove2me | Theorems.hex_24.hex_54.Thm_OracleDistill_lemma_37
-- name    : OracleDistill.lemma_37
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:37.027792+00:00
-- url     : https://prove2.me/theorems/2454b7f1-d85d-5a95-a6a3-00d51470ce18
-- title:
--   Lemma 37 — Σ_z ΛC(z) ≤ N/Mr
-- statement:
--   (Total bound on query power; arXiv:2609.31596v1, Lemma 37, p. 82). Let `P` satisfy the KLC for `r` errors with KL matrix `C`. Then `∑_z Λ_C(z) ≤ N/M_r` (F13), `N = 2^n`. (`P` is a nonzero orthogonal projector, i.e. a codespace.)
--
--   Differences from the source:
--   - reading: "Let P satisfy the KLC" → P a nonzero orthogonal projector (a codespace); reason: for P = 0 the KL matrix is arbitrary and (F13) fails (e.g. C = 100·I); the proof uses Tr C = M_r, which needs P ≠ 0
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 37, p. 82

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 37** (Total bound on query power; arXiv:2609.31596v1, Lemma 37, p. 82). Let `P` satisfy the
KLC for `r` errors with KL matrix `C`. Then `∑_z Λ_C(z) ≤ N/M_r` (F13), `N = 2^n`.
(`P` is a nonzero orthogonal projector, i.e. a codespace.) -/
theorem lemma_37 {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (hP : IsProj P) (hP0 : P ≠ 0)
    (C : Matrix (Kr n r) (Kr n r) ℂ) (hKLC : KLC r P C) :
    ∑ z : Bits n, christoffel C z ≤ (2 : ℝ) ^ n / Mr n r := by sorry

end OracleDistill
