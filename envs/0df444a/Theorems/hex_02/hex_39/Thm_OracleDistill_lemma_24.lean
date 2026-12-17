-- Prove2me | Theorems.hex_02.hex_39.Thm_OracleDistill_lemma_24
-- name    : OracleDistill.lemma_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:32.82953+00:00
-- url     : https://prove2.me/theorems/023925c1-80bc-59f1-8be4-427dd7f6c94a
-- title:
--   Lemma 24 — EOC ⇔ 2r-wise uniform marginals
-- statement:
--   (Error orthogonality as uniform marginals; arXiv:2609.31596v1, Lemma 24, p. 64). The seed state `|Θ_s⟩` satisfies the EOC (A2) if and only if its computational-basis distribution `p(z) = |⟨z|Θ_s⟩|²` has uniform marginal distributions on every subset of at most `2r` bits. (The seed is a unit vector; the marginal on `S` of the assignment `s|_S` is `2^{-|S|}`.)
--
--   Differences from the source:
--   - encoding: uniform marginals on every subset of at most 2r bits → for every S with |S| ≤ 2r and every assignment s, ∑_{z|_S = s|_S} |⟨z|Θ_s⟩|² = 2^{−|S|}; the seed is a unit vector; reason: definition of a uniform marginal
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 24, p. 64

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 24** (Error orthogonality as uniform marginals; arXiv:2609.31596v1, Lemma 24, p. 64). The
seed state `|Θ_s⟩` satisfies the EOC (A2) if and only if its computational-basis distribution
`p(z) = |⟨z|Θ_s⟩|²` has uniform marginal distributions on every subset of at most `2r` bits.
(The seed is a unit vector; the marginal on `S` of the assignment `s|_S` is `2^{-|S|}`.) -/
theorem lemma_24 {n : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (r : ℕ) :
    EOC Θs r ↔ ∀ S : Finset (Fin n), S.card ≤ 2 * r → ∀ s : Bits n,
      (∑ z : Bits n, if ∀ i ∈ S, z i = s i then ‖Θs z‖ ^ 2 else 0) = (1 / 2 : ℝ) ^ S.card := by sorry

end OracleDistill
