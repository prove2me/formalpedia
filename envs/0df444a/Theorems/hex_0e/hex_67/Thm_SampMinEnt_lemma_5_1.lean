-- Prove2me | Theorems.hex_0e.hex_67.Thm_SampMinEnt_lemma_5_1
-- name    : SampMinEnt.lemma_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:42.492827+00:00
-- url     : https://prove2.me/theorems/0e677624-69e6-5190-b67d-9da077b638f1
-- title:
--   Lemma 5.1, p. 17 — (i) extraction of $\ell\le H_{\min}(X|E)-2\log\frac1\varepsilon$ bits; (ii) $\varepsilon$-uniform $f(X)$ implies $H^{2\varepsilon}_{\min}(X|E)\ge\ell$
-- statement:
--   Let $X$ be a finite alphabet and $\ell\in\mathbb N$. (i) For every $\varepsilon>0$ there is $f:X\times X\to\{0,1\}^\ell$ such that for every system $E$ and every state $\rho_{XE}$ classical on $X$ with $\ell\le H_{\min}(X|E)_\rho-2\log\frac1\varepsilon$, $\frac12\|\rho_{f(X,Y)YE}-\rho_{U_{\{0,1\}^\ell}}\otimes\rho_Y\otimes\rho_E\|\le\varepsilon$, with $Y$ uniform on $X$ and independent. (ii) For every state $\rho_{XE}$ classical on $X$, every $f:X\to\{0,1\}^\ell$ and $\varepsilon\ge0$: $\frac12\|\rho_{f(X)E}-\rho_{U_{\{0,1\}^\ell}}\otimes\rho_E\|\le\varepsilon$ implies $H^{2\varepsilon}_{\min}(X|E)_\rho\ge\ell$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - reading: f : X × X → {0,1}^ℓ 'independent of ρ_XE' → ∃ f (depending only on X, ℓ, ε) ∀ E ∀ ρ_XE; reason: the function is fixed before the state and the adversary system
--   - encoding: (i) for any ℓ ≤ H_min(X|E) − 2 log 1/ε → ε > 0; reason: at ε = 0 the bound is −∞ and (i) is empty; Lean's log(1/0) = 0 would change it
--   - encoding: Y a uniform and independent seed on X → ρ_{f(X,Y)YE} = Σ_y |X|^{−1}|y⟩⟨y| ⊗ ρ_{f(X,y)E} (seededOutput); reason: the state of an independent uniform seed
--   - encoding: {0,1}^ℓ → Fin ℓ → Bool; reason: Lean encoding of bit strings
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 5.1, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_13.hex_b8.Def_SampMinEnt_Samp

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 5.1, p. 17: "Consider a state ρ_XE where X is classical.
Let ρ_{U_{{0,1}^ℓ}} denote the completely mixed state on {0,1}^ℓ. Then (i) For any
ℓ ≤ H_min(X|E) − 2 log 1/ε, there is a function f : X × X → {0,1}^ℓ (independent of ρ_XE) which
extracts an ℓ-bit string Z = f(X, Y) from X, such that Z is ε-close to uniform and independent of
(E, Y), where Y is a uniform and independent seed. In formulae, we have
½‖ρ_{f(X,Y)YE} − ρ_{U_{{0,1}^ℓ}} ⊗ ρ_Y ⊗ ρ_E‖ ≤ ε. (ii) For any function f : X → {0,1}^ℓ and ε ≥ 0,
the inequality ½‖ρ_{f(X)E} − ρ_{U_{{0,1}^ℓ}} ⊗ ρ_E‖ ≤ ε implies H^{2ε}_min(X|E)_ρ ≥ ℓ."
In (i) `f` depends only on the alphabet `X`, `ℓ` and `ε` and works for every system `E` and every
cq state; `ε > 0` (at ε = 0 the bound 2 log 1/ε is +∞). Bit strings are `Fin ℓ → Bool`;
`ρ_{f(X,Y)YE} = Σ_y |X|^{−1}|y⟩⟨y| ⊗ ρ_{f(X,y)E}` (`seededOutput` with the uniform seed).
-/

namespace SampMinEnt

/-- Lemma 5.1 (i) and (ii). -/
theorem lemma_5_1 {x : Type} [Fintype x] [DecidableEq x] (ℓ : ℕ) :
    -- (i) extraction by a fixed function with a uniform seed `Y ∈ X`
    (∀ ε : ℝ, 0 < ε → ∃ f : x × x → (Fin ℓ → Bool),
      ∀ (E : Type) [Fintype E] [DecidableEq E] (ρ : Matrix (x × E) (x × E) ℂ),
        IsDensity ρ → IsClassicalOn ρ →
          ((ℓ : ℝ) : EReal) ≤ Hmin ρ - ((2 * Real.logb 2 (1 / ε) : ℝ) : EReal) →
            traceNorm (seededOutput (fun x₀ y₀ => f (x₀, y₀)) (fun _ => (Fintype.card x : ℝ)⁻¹) ρ -
              Matrix.kroneckerMap (· * ·) (mixedState (Fin ℓ → Bool))
                (Matrix.kroneckerMap (· * ·) (mixedState x) (ptraceLeft ρ))) / 2 ≤ ε) ∧
    -- (ii) a near-uniform function value certifies smooth min-entropy
    (∀ (E : Type) [Fintype E] [DecidableEq E] (ρ : Matrix (x × E) (x × E) ℂ),
      IsDensity ρ → IsClassicalOn ρ → ∀ (f : x → (Fin ℓ → Bool)) (ε : ℝ), 0 ≤ ε →
        traceNorm (pushClassical f ρ -
            Matrix.kroneckerMap (· * ·) (mixedState (Fin ℓ → Bool)) (ptraceLeft ρ)) / 2 ≤ ε →
          ((ℓ : ℝ) : EReal) ≤ HminSmooth (2 * ε) ρ) := by sorry

end SampMinEnt
