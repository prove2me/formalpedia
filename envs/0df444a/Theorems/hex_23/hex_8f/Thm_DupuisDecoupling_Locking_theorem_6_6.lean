-- Prove2me | Theorems.hex_23.hex_8f.Thm_DupuisDecoupling_Locking_theorem_6_6
-- name    : DupuisDecoupling.Locking.theorem_6_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:03.646454+00:00
-- url     : https://prove2.me/theorems/238fc50a-7c62-56d4-89ab-190e116b0588
-- title:
--   Theorem 6.6 (corrected: $|C||K|=N$ and $|K|\ge2/\varepsilon^2$) — a single unitary locks $N$ messages against every measurement of the cyphertext
-- statement:
--   Let $\{|\psi_m\rangle\}_{m=1}^N$ be an orthonormal family in $CK$ with $|C||K|=N$, and $\rho^{MCK}=\frac1N\sum_{m=1}^N|m\rangle\langle m|^M\otimes|\psi_m\rangle\langle\psi_m|^{CK}$. Let $0<\varepsilon\le e^{-2}$, $N\ge8\sqrt2/\varepsilon$,
--   $$|K|\ge\frac{32}{\varepsilon}\sqrt{\log\Big(\frac{4N^2}{\varepsilon}\Big)\ln(1/\varepsilon)}\quad\text{and}\quad|K|\ge\frac2{\varepsilon^2}.$$
--   Then there exists a unitary $U^{CK}$ such that for every measurement $\mathcal M^{C\to X}$ (every POVM on $C$ with finitely many outcomes)
--   $$\big\|\mathcal M(\operatorname{Tr}_K[U\cdot\rho^{MCK}])-\mathcal M(\pi^C)\otimes\rho^M\big\|_1\le7\varepsilon.$$
--
--   Differences from the source:
--   - correction: orthonormal |ψ_m⟩ in CK, i.e. |C||K| ⩾ N (p. 92: "total dimension at least N") → |C||K| = N; reason: false when |C| ⩾ 2N|K|: for every U, the measurement {P, I − P} with P the projector onto the span of the supports of the N reduced states Tr_K[U·ψ_m] (dimension ⩽ N|K| ⩽ |C|/2) gives deviation 2(1 − Tr P/|C|) ⩾ 1 > 7ε. The proof needs |C| = N/|K| (constraint on n, p. 97) and ζ^C = π^C (proof of Lemma 6.4, p. 95), and §6.2 uses the scheme with |C||K| = 2ⁿ = N. Excluded without a counterexample: N < |C||K| with |C| < 2N|K|, where the printed claim is neither proved by the thesis nor refuted (HARD.md); see DISPROOF.md
--   - correction: no lower bound on |K| beyond (32/ε)√(log(4N²/ε) ln(1/ε)) → also |K| ⩾ 2/ε²; reason: the proof's final bound is 2^{½ log 2 − ½ log|K|} + 4ε + r + ε = √(2/|K|) + 6ε (k = 2, r = ε, p. 96-97), which is ⩽ 7ε only if |K| ⩾ 2/ε². The printed statement is false: ε = 10⁻⁸, |K| = 2³⁸, |C| = 2⁴², N = 2⁸⁰ satisfy every printed hypothesis and |C||K| = N, yet for every U a Haar-random basis measurement of C has expected deviation ⩾ (|C|/(|C|+1))^{3/2}√(1/|K| − 1/|C|)/3 ≈ 6.2·10⁻⁷ > 7ε (fourth-moment bound on ⟨v|ρ_m^C|v⟩); see DISPROOF.md
--   - reading: ε ⩽ e^{−2} with no lower bound → 0 < ε ⩽ e^{−2}; reason: the hypotheses divide by ε and take ln(1/ε)
--   - generalization: measurement superoperators M^{C→X} (no quantum residue: rank-one POVM elements) → every POVM with finitely many outcomes (X any finite type); reason: the thesis's measurements are such POVMs; a general POVM is a coarse-graining of a rank-one POVM
--   - encoding: "for all measurement operators M^{C→X}" → ∀ (X : Type) [Fintype X] (E : X → Matrix C C ℂ), IsPOVM E → …; reason: outcome sets are finite types; same measurements
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 6.6, p. 96

import Mathlib
import Definitions.hex_c0.hex_4a.Def_DupuisDecoupling_Locking_Basic

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Theorem 6.6** (p. 96), corrected: `|C||K| = N` and `|K| ⩾ 2/ε²` added. Let
`ρ^{MCK} = (1/N) Σ_{m=1}^N |m⟩⟨m|^M ⊗ |ψ_m⟩⟨ψ_m|^{CK}` for orthonormal `|ψ_m⟩ ∈ CK` with
`|C||K| = N`, and let `0 < ε ⩽ e^{−2}`, `N ⩾ 8√2/ε`,
`|K| ⩾ (32/ε) √(log(4N²/ε) ln(1/ε))` and `|K| ⩾ 2/ε²`. Then there is a unitary `U^{CK}` such
that every measurement `M^{C→X}` (any POVM on `C` with finitely many outcomes) satisfies
`‖M(Tr_K[U · ρ^{MCK}]) − M(π^C) ⊗ ρ^M‖₁ ⩽ 7ε`. -/
theorem theorem_6_6 {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
    (N : ℕ) (ψ : Fin N → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    (hdim : Fintype.card C * Fintype.card K = N)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-2))
    (hN : 8 * Real.sqrt 2 / ε ≤ (N : ℝ))
    (hK : 32 / ε * Real.sqrt (Real.logb 2 (4 * (N : ℝ) ^ 2 / ε) * Real.log (1 / ε))
      ≤ (Fintype.card K : ℝ))
    (hK2 : 2 / ε ^ 2 ≤ (Fintype.card K : ℝ)) :
    ∃ U ∈ Matrix.unitaryGroup (C × K) ℂ,
      ∀ (X : Type) [Fintype X] [DecidableEq X] (E : X → Matrix C C ℂ), IsPOVM E →
        lockingDeviation ψ U E ≤ 7 * ε := by sorry

end DupuisDecoupling.Locking
