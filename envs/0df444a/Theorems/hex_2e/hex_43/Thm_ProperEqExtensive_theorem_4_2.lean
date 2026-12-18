-- Prove2me | Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2
-- name    : ProperEqExtensive.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:50.187978+00:00
-- url     : https://prove2.me/theorems/2e437392-4ae5-5af3-89fe-a89e83ed7e3e
-- title:
--   Theorem 4.2 — ε̂-proper and ε-sequentially proper best responses imply one another; sequentially proper = normal-form proper equilibria (corrected: (1) for ε̂N ≤ ε, (2) for ε ≤ 1)
-- statement:
--   For a tree-form decision problem with $d=|\Sigma|$ sequences and $N=|S|$ pure strategies, $u\in\mathbb R^\Sigma$, $\varepsilon>0$ and $\hat\varepsilon=\varepsilon^{N+1}/(8N^2d)$: (1) if $\hat\varepsilon N\le\varepsilon$ (in particular if $\varepsilon\le1$), every $\hat\varepsilon$-proper best response (Definition 3.1 on $X=\mathrm{conv}\,S$) is an $\varepsilon$-sequentially proper best response; (2) if $\varepsilon\le1$, every $\hat\varepsilon$-sequentially proper best response is an $\varepsilon$-proper best response. Moreover, in every extensive-form game, a profile is a sequentially proper equilibrium if and only if it is a normal-form proper equilibrium.
--
--   Differences from the source:
--   - correction: ε > 0 → clause (1) under ε̂N ≤ ε, clause (2) under ε ≤ 1; reason: both clauses fail for ε = 100: one decision with actions a, b, u = (0,1,0), N = 2, d = 3, ε̂ ≈ 10417; x = (1, 10⁻⁴, 1 − 10⁻⁴) is ε̂-proper and ε̂-sequentially proper but neither 100-sequentially proper nor 100-proper; the proof of (1) uses exactly ε̂N ≤ ε, the proof of (2) uses ε̂ ≤ ε/(8N²d) (Lemma 4.6), i.e. ε ≤ 1, which also gives ε̂ < 1/N² and ε̂ ≤ 1/(2N²d)
--   - correction: "ε-sequentially proper best response" (after the convention following Lemma 4.1) → conditions 1-2 of p. 10 (fully mixed, order condition), without the (ε/2)^d floor of LP (4); reason: with the floor, clause (1) is false for every ε (in the example above with ε = 1/2, x = (1, 1 − 10⁻⁶, 10⁻⁶) is ε̂-proper but 10⁻⁶ < (1/4)³); the proof never uses the floor
--   - reading: "the sequentially proper equilibria coincide with the normal-form proper equilibria" → for every extensive-form game Γ and profile x: IsSeqProperEq ↔ IsNFProperEqPoint; reason: equilibria as limits of ε-equilibria with ε → 0⁺ (p. 10, Definition 2.5)
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Theorem 4.2, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Theorem 4.2, p. 10 (PDF 12) (corrected: (1) for `ε̂N ≤ ε`, (2) for `ε ≤ 1`):
for a tree-form decision problem with `d = |Σ|` sequences and `N = |S|` pure sequence-form
strategies, a utility vector `u`, `ε > 0` and `ε̂ = ε^{N+1}/(8N²d)`: (1) if `ε̂ N ≤ ε` (in
particular if `ε ≤ 1`), every `ε̂`-proper best response is an `ε`-sequentially proper best
response, and (2) if `ε ≤ 1`, every `ε̂`-sequentially proper best response is an `ε`-proper best
response. Hence in every extensive-form game the sequentially proper equilibria coincide with the
normal-form proper equilibria. -/
theorem theorem_4_2 :
    (∀ (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ), 0 < ε →
      (T.epsHat ε * T.nPure ≤ ε →
        ∀ x, IsEpsProperBRVert T.pure u (T.epsHat ε) x → T.IsSeqProperBR u ε x) ∧
      (ε ≤ 1 → ∀ x, T.IsSeqProperBR u (T.epsHat ε) x → IsEpsProperBRVert T.pure u ε x)) ∧
    ∀ (Γ : EFG) (x : Γ.Profile), Γ.IsSeqProperEq x ↔ Γ.IsNFProperEqPoint x := by sorry

end ProperEqExtensive
