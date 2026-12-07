-- Prove2me | Theorems.hex_15.hex_0e.Thm_ForcedGapPS_Methods_second_class_eq_max_complementary
-- name    : ForcedGapPS.Methods.second_class_eq_max_complementary
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:37.994821+00:00
-- url     : https://prove2.me/theorems/150ebe97-728b-5ffe-aff9-4eec537c657a
-- title:
--   Methods, Motivating scenario (PDF 2) — $\mathbb P_L[\lambda^{**}]=\max_i\mathbb P_L[\lambda^{*i}]$
-- statement:
--   Let $(H,A,p)$ be a decoding problem with $K\ge1$ logical observables, $\sigma\in\mathbb F_2^M$ a syndrome and $\lambda^*$ a most-likely logical class for $\sigma$. Then every class $\lambda\ne\lambda^*$, in particular the second most-likely class $\lambda^{**}$, differs from $\lambda^*$ in at least one of its $K$ bits, and
--   $$\mathbb P_L[\lambda^{**}]=\max_{i=1,\dots,K}\mathbb P_L[\lambda^{*i}],$$
--   where $\mathbb P_L[\lambda^{**}]=\max\{\mathbb P_L[\lambda]:\lambda\ne\lambda^*\}$ and $\mathbb P_L[\lambda^{*i}]=\max\{\mathbb P_L[\lambda]:\lambda_i\ne\lambda^*_i\}$.
--
--   This reduces the second term of the Exact Gap to $K$ complementary-class probabilities.
--
--   Differences from the source:
--   - encoding: K logical observables (K = 0 not excluded explicitly) → hypothesis 0 < K; reason: for K = 0 there is a single logical class and λ** does not exist; the hypothesis only excludes this undefined case
--   - reading: "λ** must differ from λ* in at least one of its K bits" → every class λ ≠ λ* differs from λ* in some bit; reason: λ** is a class different from λ*; the statement covers every choice of λ**
--   - reading: λ* = argmax P_L[λ], λ** the second most-likely class, λ*i the most-likely class among those differing from λ* in bit i → λ* any maximizer of P_L (ties allowed); P_L[λ**] := max{P_L[λ] : λ ≠ λ*}, P_L[λ*i] := max{P_L[λ] : λ_i ≠ λ*_i}; reason: the paper uses only the values P_L[λ**], P_L[λ*i]; defining them as maxima makes them independent of tie-breaking
--   - generalization: a decoding instance is a syndrome σ ∈ F_2^M with an unobserved fault configuration f, H·f = σ (PDF 2) → every syndrome σ ∈ 𝔽₂^M (no f with H·f = σ required); reason: the statement does not use f; restricted to syndromes σ = H·f it is the paper's claim, and the paper itself considers syndromes inconsistent with the model (footnote 3)
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Methods, Motivating scenario, PDF 2 (P_L[λ**] = max_i P_L[λ*i])

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

namespace ForcedGapPS.Methods

/-- Methods, Motivating scenario (arXiv:2605.20346v2, PDF 2). Let `K ≥ 1` and let `λ*` be a
most-likely logical class for the syndrome `σ`. Every class `λ ≠ λ*` (in particular the second
most-likely class `λ**`) differs from `λ*` in at least one of its `K` bits, and
`P_L[λ**] = max_{i=1,…,K} P_L[λ*i]`, where `P_L[λ**] = max {P_L[λ] : λ ≠ λ*}` and
`P_L[λ*i] = max {P_L[λ] : λ_i ≠ λ*_i}`. -/
theorem second_class_eq_max_complementary {M N K : ℕ} (hK : 0 < K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) (lstar : Fin K → ZMod 2) (hstar : D.IsMostLikelyClass σ lstar) :
    (∀ lam : Fin K → ZMod 2, lam ≠ lstar → ∃ i, lam i ≠ lstar i) ∧
      D.secondValue σ lstar = ⨆ i : Fin K, D.compValue σ lstar i := by sorry

end ForcedGapPS.Methods
