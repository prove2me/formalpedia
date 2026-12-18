-- Prove2me | Theorems.hex_30.hex_5f.Thm_TTIDecodePTAS_property_7_toric
-- name    : TTIDecodePTAS.property_7_toric
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:32.125566+00:00
-- url     : https://prove2.me/theorems/305f3366-24ca-59aa-87a6-228289d72b19
-- title:
--   Property 7 holds for every toric-code syndrome (corrected: clause 3 reads $\operatorname{supp}e'\cap T'\subseteq T$)
-- statement:
--   Consider the toric code in TTI form ($q=2$) with the one-unit buffer. There are constants $g,\beta$ such that for every $s_0\ge3$, every $L=s_0 2^{i_0}$, every line offsets $(c,d)$ and **every** syndrome $\sigma$, $\sigma$ has the Patching Property 7 with constants $g,\beta$: for every shift $(a,b)$, every error $e_0$ with syndrome $\sigma$ and every line segment $T$ of length $s$, the restriction $e$ of $e_0$ to the interior of $T$ is equivalent to an error $e'$ supported on $B_T$ with
--
--   1. $|e'|\le gs$,
--   2. $|\operatorname{supp}e'\cap T|\le\beta$,
--   3. $\operatorname{supp}e'\cap T'\subseteq T$ for every other segment $T'$ of level at most that of $T$.
--
--   For the toric code no restriction on the syndrome is needed; the general case is Lemma 11.
--
--   **Formalization Note** The constants are uniform in $L$, $\sigma$ and the shift, as the proof of Theorem 1 requires (the paper's proof gives $g=\beta=4$).
--
--   Differences from the source:
--   - correction: Property 7 clause 3 "supp e′ ∩ T′ = ∅ for any other T′ of level ≤ level(T)" (p. 12) → supp e′ ∩ T′ ⊆ T; reason: as printed it forbids support on T whenever T lies inside a longer collinear T′ (every T of level ≥ 2 on a lower-level line), contradicting clause 2; for the toric code e₀ = one X on a horizontal edge of T has excitations on both sides of T and any equivalent e′ inside B_T must use a qubit of T, so the printed property fails; the paper's proof of clause 3 is Lemma 6, which concerns B_T ∖ T (DISPROOF.md §1)
--   - reading: s₀ (a power of two, s₀ ≥ 192qw/ε in the main proof) → any s₀ ≥ 3; reason: the proof invokes Lemma 6, whose hypothesis is s₀ ≥ 3
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Property 7 and "Proof (toric code)", pp. 11–12 (PDF 11–12), Fig. 3(d)–(f)

import Mathlib
import Definitions.hex_3a.hex_5a.Def_TTIDecodePTAS_Properties

namespace TTIDecodePTAS

/-- **Property 7 for the toric code** (p. 12, "Proof (toric code)"). There are constants `g, β` such
that for every `s₀ ≥ 3`, `L = s₀ 2^{i₀}`, offsets `(c, d)` and every syndrome `σ` of the toric code,
`σ` has the Patching Property 7 with constants `g, β` and the one-unit buffer. -/
theorem property_7_toric :
    ∃ g β : ℝ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
      ∀ c d : ℕ, c < s0 → d < s0 → ∀ σ : Gen toricCode L → ZMod 2,
        Patching toricCode s0 i0 c d 1 σ g β := by sorry

end TTIDecodePTAS
