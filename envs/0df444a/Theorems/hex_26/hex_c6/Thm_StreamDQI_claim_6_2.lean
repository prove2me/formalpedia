-- Prove2me | Theorems.hex_26.hex_c6.Thm_StreamDQI_claim_6_2
-- name    : StreamDQI.claim_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:49.357898+00:00
-- url     : https://prove2.me/theorems/26c695e3-223d-5e4c-a908-8d975152dc9a
-- title:
--   Claim 6.2 (proof of Lemma 6.1) (p. 26): each dangerous candidate is a solution with probability at most e^{−32n/h²}
-- statement:
--   Setting of Section 6.1: $\alpha\in(3/4,1]$, $h=\ln n$, $k=\lceil h\rceil$ parties, $\zeta=2\alpha-1-10/\ln q$, a fixed matching structure with uniform orientation bits, a deterministic subcube protocol $\Pi$, the path stopped just before its first node with $\sum_i|F_i(v)|>T$, and $c_1,c_2,\dots$ the codewords that become dangerous after the root in order of first appearance (ties by a fixed order), padded with $\bot$. There is $n_0(\alpha)$ such that for $n\ge n_0$ and every $j$, $\Pr[c_j\ne\bot\text{ and }\mathrm{err}_F(c_j)\le(1-\alpha)n]\le e^{-32n/h^2}$.
--
--   Differences from the source:
--   - generalization: a fully verified deterministic subcube protocol → any deterministic subcube protocol (every complete-message node a subcube rectangle); reason: the proof of Claim 6.2 uses only the subcube structure at the entry node; full verification is used later, for property (ii)
--   - generalization: parties hold consecutive row blocks of size at most ⌈n/k⌉ in the fixed group order → any assignment of rows to the k parties with at most ⌈n/k⌉ rows each; reason: the proof uses only the block-size bound (6.5); consecutive blocks are a special case
--   - generalization: ties broken by a fixed order → ties broken by any fixed injective key on codewords; reason: any fixed order is such a key
--   - reading: the claim inside the proof of Lemma 6.1 (where q ≥ Ω_{α,A}(1)) → for n ≥ n₀(α); reason: (6.5) t ≥ 2(1 − α)n + 8n/h needs 10n/ln q − n/h − 2 ≥ 8n/h, true only for n large enough; stated with the threshold the context supplies
-- source:
--   arXiv:2610.01902v2, Claim 6.2, p. 26

import Mathlib
import Definitions.hex_f4.hex_67.Def_StreamDQI_Protocols

set_option autoImplicit false

namespace StreamDQI

/-- **Claim 6.2** (arXiv:2610.01902v2, p. 26). Setting of Section 6.1: `α ∈ (3/4, 1]`,
`h = ln n`, `k = ⌈h⌉` parties each owning at most `⌈n/k⌉` rows, `ζ = 2α − 1 − 10/ln q`, a fixed
matching structure (excluded jets `ξ_i`, perfect matchings of `Σ ∖ {ξ_i}`) with uniform
orientation bits, a deterministic subcube protocol `Π` (every complete-message node is a subcube
rectangle), the path stopped just before its first node with `∑_i |F_i(v)| > T`, and
`c_1, c_2, …` the codewords of `C_H` that become dangerous after the root, in order of first
appearance (ties broken by a fixed order), padded with `⊥`. Then for `n ≥ n₀(α)` and every `j`,
`Pr[c_j ≠ ⊥ and err_F(c_j) ≤ (1 − α) n] ≤ e^{−32 n/h²}`. -/
theorem claim_6_2 (α : ℝ) (hα : 3 / 4 < α) (hα1 : α ≤ 1) :
    ∃ n₀ : ℕ, ∀ (ℓ q : ℕ) [Fact q.Prime], 1 ≤ ℓ → n₀ ≤ q - 1 →
      ∀ owner : Fin (q - 1) → Fin (numParties q),
        (∀ a, (Finset.univ.filter fun i => owner i = a).card ≤
          ⌈((q : ℝ) - 1) / (numParties q : ℝ)⌉₊) →
      ∀ (ms : Matching q ℓ) (T : ℝ) (ord : (Fin (q - 1) → Sym q ℓ) → ℕ), Function.Injective ord →
      ∀ {O : Type} (Pi : MProt (numParties q) (fun a => PartyBits q ℓ (numParties q) owner a → Bool) O),
        (∀ x, ∀ R ∈ Pi.pathRects (fun _ => Set.univ) x, ∀ a, IsSubcube (R a) (fixedCoords (R a))) →
        ∀ j : ℕ,
          orientProb owner (fun x => ∃ c, candidate ms (zetaOf α q) T ord Pi x j = some c ∧
              (errF ms x c : ℝ) ≤ (1 - α) * ((q : ℝ) - 1)) ≤
            Real.exp (-(32 * ((q : ℝ) - 1) / Real.log ((q : ℝ) - 1) ^ 2)) := by sorry

end StreamDQI
