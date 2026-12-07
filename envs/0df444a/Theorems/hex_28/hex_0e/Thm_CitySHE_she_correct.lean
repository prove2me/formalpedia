-- Prove2me | Theorems.hex_28.hex_0e.Thm_CitySHE_she_correct
-- name    : CitySHE.she_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:26:02.368282+00:00
-- url     : https://prove2.me/theorems/280efbc5-7ec4-5c90-825c-a179b122abbe
-- title:
--   Correctness of evaluation and compaction (Claim B.5)
-- statement:
--   Let $\Psi$ be an LHE scheme and $k_L$ LHE key coins with correct linear evaluation ($\mathsf{LinOK}$). Fix $s\in F^n$, LHE encryption coins $r$, matrices $C_{\mathrm{ek}}$, and the evaluation key $(\mathrm{ek}_{\mathrm{LHE}},C_{\mathrm{ek}},(\mathrm{LHE.Enc}(\tilde s_i;r_i))_i)$. Let $D_{ij}$, $i<M$, $j<d$, be independent $(t,\varepsilon)$-good distributions for $\mu_{ij}$ under $s$. Then
--   $$\Pr\Bigl[\mathrm{LHE.Dec}\Bigl(\mathsf{compact}\Bigl(\sum_{i<M}\prod_{j<d}C_{ij}\Bigr)\Bigr)\ne\sum_{i<M}\prod_{j<d}\mu_{ij}\Bigr]\ \le\ M\varepsilon\sum_{j<d}t^j.$$
--   Independence of the operands is assumed, as in Claims B.3 and B.4; correlations through a shared evaluation key are not covered.
-- source:
--   H. Corrigan-Gibbs, A. Henzinger, Y. T. Kalai, V. Vaikuntanathan, Somewhat Homomorphic Encryption from Linear Homomorphism and Sparse LPN, EUROCRYPT 2025, https://eprint.iacr.org/2024/1760 (Construction 3.2, Theorem 3.1, Lemma 2.4, Appendix B Claims B.1-B.5)

import Definitions.hex_19.hex_27.Def_CitySHE

namespace CitySHE

/-- **Correctness of compaction after evaluation** (Claim B.5 with the straight-line
strategy). Fix an LHE key that evaluates linear functions correctly and its encryptions of
`ext s` (the GSW part `cek` of the evaluation key plays no role in compaction). For
independent `(t, ε)`-good distributions `D i j` for `μ i j`, compacting and decrypting
`Σᵢ Πⱼ Cᵢⱼ` fails to return `Σᵢ Πⱼ μᵢⱼ` with probability at most `M ε Σ_{j<d} tʲ`.
Independence is assumed as in Claims B.3–B.4; correlations through a shared evaluation key
or reused inputs are not covered. -/
theorem she_correct {q n : ℕ} [NeZero q] (Ψ : LHE q n) (kL : Ψ.KC) (hL : LinOK Ψ kL)
    (s : Fin n → ZMod q) (r : Fin (n + 1) → Ψ.RC) (cek : Fin (n + 1) → Mat q n)
    {Ω : Type} [Fintype Ω] {M d : ℕ} (D : Fin M → Fin d → Ω → Mat q n)
    (μ : Fin M → Fin d → ZMod q) (t : ℕ) (ε : ℝ) (h : ∀ i j, Good (D i j) s (μ i j) t ε) :
    prob (fun ω : Fin M → Fin d → Ω =>
        Ψ.dec (Ψ.keygen kL).1
          (compact Ψ ((Ψ.keygen kL).2, cek, fun i => Ψ.enc (Ψ.keygen kL).1 (ext s i) (r i))
            (∑ i, (List.ofFn fun j => D i j (ω i j)).prod)) ≠
          ∑ i, (List.ofFn fun j => μ i j).prod) ≤
      M * (ε * ∑ j ∈ Finset.range d, (t : ℝ) ^ j) := by
  sorry

end CitySHE
