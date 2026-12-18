-- Prove2me | Theorems.hex_30.hex_d4.Thm_OracleDistill_lemma_21
-- name    : OracleDistill.lemma_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:52:28.648134+00:00
-- url     : https://prove2.me/theorems/30d482ee-2a78-5056-ba75-7fdf28b090fd
-- title:
--   Lemma 21 — the conditions of Lemma 19 hold for all large n below the constant threshold
-- statement:
--   (Constant threshold for the conditions of Lemma 19; arXiv:2609.31596v1, Lemma 21, p. 56). For any constants `α`, `α_seq`, precision `ϵ = ϵ(n) ∈ (0, 1)` and `m` with `log₂ m = o(n)`, let the query states satisfy the EOC for `r = ⌊αn⌋` errors with matched query power `η`. Suppose `ν = limsup (1/n) log₂(1/ϵ) < ∞`, `h ≥ limsup (1/n) log₂(1/η)`, `B ≤ liminf 2b(n)` (C41), for constants `h > 0`, `B ≥ 0` such that `α, α_seq, h, B, ν` satisfy condition (i) or (ii) of Lemma 20, and let `p_th` be the threshold of that lemma. Then for every constant `p < p_th` and all sufficiently large `n`, the three conditions of Lemma 19 hold: `p < 3/4`, `p_eff ≤ min{α_seq, 1/2}`, and (C35). Encoded: `p ≥ 0`; `ν` is a real number equal to the limsup; `η(n) > 0`; `m(n) ≥ 1`.
--
--   Differences from the source:
--   - encoding: ν := limsup (1/n) log₂(1/ϵ) < ∞; sequences of seed states and matched query powers → a real ν with decayRate ϵ = ν; Θ_s : (n : ℕ) → Bits n → ℂ with EOC for ⌊αn⌋; η(n) = matchedPower (Θ_s n) > 0; m(n) ≥ 1; p ≥ 0; reason: finite decay rate as a real number; positive η is implicit in h ≥ limsup (1/n)log₂(1/η) and L₀
--   - encoding: B ≤ liminf 2b(n), h ≥ limsup (1/n) log₂(1/η) → both in EReal; reason: b(n) may be +∞
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 21, p. 56

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_b1.hex_d1.Def_OracleDistill_IidProtocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 21** (Constant threshold for the conditions of Lemma 19; arXiv:2609.31596v1, Lemma 21,
p. 56). For any constants `α`, `α_seq`, precision `ϵ = ϵ(n) ∈ (0, 1)` and `m` with `log₂ m = o(n)`,
let the query states satisfy the EOC for `r = ⌊αn⌋` errors with matched query power `η`. Suppose
`ν = limsup (1/n) log₂(1/ϵ) < ∞`, `h ≥ limsup (1/n) log₂(1/η)`, `B ≤ liminf 2b(n)` (C41), for
constants `h > 0`, `B ≥ 0` such that `α, α_seq, h, B, ν` satisfy condition (i) or (ii) of Lemma 20,
and let `p_th` be the threshold of that lemma. Then for every constant `p < p_th` and all
sufficiently large `n`, the three conditions of Lemma 19 hold: `p < 3/4`, `p_eff ≤ min{α_seq, 1/2}`,
and (C35).
Encoded: `p ≥ 0`; `ν` is a real number equal to the limsup; `η(n) > 0`; `m(n) ≥ 1`. -/
theorem lemma_21 (α αseq h B ν : ℝ) (hh : 0 < h) (hB : 0 ≤ B)
    (hcond : (0 < α ∧ α < αseq ∧ αseq ≤ 1 / 2) ∨ (0 < α ∧ α ≤ 1 / 2 ∧ αseq = 1 ∧ B - 1 < h + ν))
    (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (hν : decayRate ϵ = (ν : EReal))
    (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (Θs : (n : ℕ) → Bits n → ℂ) (hEOC : ∀ n, EOC (Θs n) (Nat.floor (α * n)))
    (hη : ∀ n, 0 < matchedPower (Θs n))
    (hhη : limsup (fun n : ℕ => ((Real.logb 2 (1 / matchedPower (Θs n)) / n : ℝ) : EReal)) atTop
      ≤ (h : EReal))
    (hBb : (B : EReal) ≤ liminf (fun n : ℕ =>
      2 * bDecay (Θs n) (Nat.floor (α * n)) (Nat.floor (αseq * n))) atTop)
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < thr α αseq h B ν) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, p < 3 / 4 ∧ peffOf p ≤ min αseq (1 / 2) ∧
      Cond35 (Θs n) (Nat.floor (α * n)) (Nat.floor (αseq * n)) (m n) α αseq p (ϵ n) := by sorry

end OracleDistill
