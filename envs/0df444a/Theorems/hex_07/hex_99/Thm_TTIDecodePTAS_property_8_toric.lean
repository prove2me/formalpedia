-- Prove2me | Theorems.hex_07.hex_99.Thm_TTIDecodePTAS_property_8_toric
-- name    : TTIDecodePTAS.property_8_toric
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:59.269042+00:00
-- url     : https://prove2.me/theorems/0799903d-28f0-559c-adbd-c0acd35b78ec
-- title:
--   Property 8 holds for every toric-code syndrome (corrected: clause 3 bounds the weight increase)
-- statement:
--   Consider the toric code in TTI form ($q=2$) with the one-unit buffer. There are constants $g',\beta'$ such that for every $s_0\ge3$, every $L=s_0 2^{i_0}$, every line offsets $(c,d)$, every portal parameter $m'\ge2$ (so $m=(3m'-2)q$) and **every** syndrome $\sigma$, $\sigma$ has the Rerouting Property 8 with constants $g',\beta'$: for every shift $(a,b)$, every error $e_0$ with syndrome $\sigma$ and every level-$i$ segment $T$, the restriction $e$ of $e_0$ to the interior of $T$ is equivalent to an error $e'$ supported on $B_T$ with
--
--   1. $\operatorname{supp}e'\cap T\subseteq P_T$,
--   2. $|\operatorname{supp}e'\cap T|\le\beta'|e|$,
--   3. $$|e'|\le\Bigl(1+\frac{g'L}{2^i m}\Bigr)|e|.$$
--
--   For the toric code no restriction on the syndrome is needed; the general case is Lemma 12.
--
--   **Formalization Note** The constants are uniform in $L$, $m'$, $\sigma$ and the shift (the paper's proof gives $\beta'=1$, $g'=32$).
--
--   Differences from the source:
--   - correction: Property 8 clause 3 "|e′| ≤ (g′L/(2^i m))|e|" (p. 12) → |e′| ≤ (1 + g′L/(2^i m))|e|; reason: on a segment of length L/2^i < m/g′ every vertex is a portal and a single-qubit e forces |e′| ≥ 1 > g′L/(2^i m), so the printed clause fails for every constant g′ once m grows with L; the proof of Theorem 5 (Eq. (11)) uses the clause only as the cost |e′| − |e| (DISPROOF.md §2)
--   - reading: s₀ a power of two → any s₀ ≥ 3, and m′ ≥ 2; reason: the proof uses Lemma 6 (s₀ ≥ 3) and states "assuming m′ ≥ 2" (p. 13)
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Property 8 and "Proof (toric code)", pp. 12–13 (PDF 12–13), Fig. 3(g)–(h)

import Mathlib
import Definitions.hex_3a.hex_5a.Def_TTIDecodePTAS_Properties

namespace TTIDecodePTAS

/-- **Property 8 for the toric code** (pp. 12–13, "Proof (toric code)"). There are constants
`g′, β′` such that for every `s₀ ≥ 3`, `L = s₀ 2^{i₀}`, offsets `(c, d)`, portal parameter `m' ≥ 2`
and every syndrome `σ` of the toric code, `σ` has the Rerouting Property 8 with constants `g′, β′`
and the one-unit buffer. -/
theorem property_8_toric :
    ∃ g' β' : ℝ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
      ∀ c d : ℕ, c < s0 → d < s0 → ∀ m' : ℕ, 2 ≤ m' → ∀ σ : Gen toricCode L → ZMod 2,
        Rerouting toricCode s0 i0 c d 1 m' σ g' β' := by sorry

end TTIDecodePTAS
