-- Prove2me | Theorems.hex_1c.hex_1c.Thm_OracleDistill_lemma_47
-- name    : OracleDistill.lemma_47
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:54.277379+00:00
-- url     : https://prove2.me/theorems/1c1c5a00-fc17-5152-bf83-d5d4bad2952d
-- title:
--   Lemma 47 — J composed near-dephasing fractional queries ≈ one dephasing Boolean query
-- statement:
--   (Composing `J` i.i.d.-dephasing fractional oracle queries; arXiv:2609.31596v1, Lemma 47, p. 98). Let `Λ` be a channel on the `n + m` oracle qubits within diamond distance `δ` of an i.i.d.-dephasing fractional oracle, `‖Λ − (D^Z_q)^{⊗(n+m)} ∘ O_f(θ)‖⋄ ≤ δ` (H5), for some `q ∈ [0, 1/2]` and `δ ≥ 0`. Then `‖Λ^{∘J} − (D^Z_{q_J})^{⊗(n+m)} ∘ O_f‖⋄ ≤ Jδ`, `1 − 2q_J = (1 − 2q)^J` (H6). (Standing assumption of App. H: `J ≥ 1`, `θ = π/J`.)
--
--   Differences from the source:
--   - encoding: Λ^{∘J}; θ = π/J → Λ ^ J (J-fold composition); fracOracle f (π/J), J ≥ 1; reason: standing assumption of App. H (PDF 97)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 47, p. 98

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 47** (Composing `J` i.i.d.-dephasing fractional oracle queries; arXiv:2609.31596v1,
Lemma 47, p. 98). Let `Λ` be a channel on the `n + m` oracle qubits within diamond distance `δ` of an
i.i.d.-dephasing fractional oracle, `‖Λ − (D^Z_q)^{⊗(n+m)} ∘ O_f(θ)‖⋄ ≤ δ` (H5), for some
`q ∈ [0, 1/2]` and `δ ≥ 0`. Then `‖Λ^{∘J} − (D^Z_{q_J})^{⊗(n+m)} ∘ O_f‖⋄ ≤ Jδ`,
`1 − 2q_J = (1 − 2q)^J` (H6). (Standing assumption of App. H: `J ≥ 1`, `θ = π/J`.) -/
theorem lemma_47 {n m : ℕ} (J : ℕ) (hJ : 1 ≤ J) (f : Bits n → Bits m)
    (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) (hΛ : IsChannel Λ) (q δ : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hclose : dnorm (Λ - iidOn (dephase q) n m ∘ₗ fracOracle f (Real.pi / J)) ≤ δ) :
    dnorm (Λ ^ J - iidOn (dephase ((1 - (1 - 2 * q) ^ J) / 2)) n m ∘ₗ boolOracle f) ≤ J * δ := by sorry

end OracleDistill
