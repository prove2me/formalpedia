-- Prove2me | Theorems.hex_0a.hex_aa.Thm_QReverseShannon_theorem_1
-- name    : QReverseShannon.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:09.536293+00:00
-- url     : https://prove2.me/theorems/0aaacf56-b45b-59e4-9ba8-34ab88268e99
-- title:
--   Theorem 1 — Classical Reverse Shannon Theorem, parts (a)-(f) (corrected: (e) reads $c+r\ge\max_pH(Y)$)
-- statement:
--   Let $\mathcal N$ be a discrete memoryless channel on finite alphabets (nonempty input alphabet) and $\mathcal N_F$ its feedback version. Then $\mathcal N\le\mathcal N_F$ and $\langle\mathcal N:p\rangle\le\langle\mathcal N_F:p\rangle$ for every $p$. Moreover: (a) $\langle\mathcal N_F:p\rangle\le I(X;Y)[c\to c]+H(Y|X)[cc]$, and for $c,r\ge0$, $\langle\mathcal N_F:p\rangle\le c[c\to c]+r[cc]$ iff $c\ge I(X;Y)$ and $c+r\ge H(Y)$. (b) $\langle\mathcal N_F\rangle\le C(\mathcal N)[c\to c]+(\max_pH(Y)-C(\mathcal N))[cc]$. (c) For $c,r\ge0$, $\langle\mathcal N:p\rangle\le c[c\to c]+r[cc]$ iff there is $W$ with $I(X;Y|W)=0$, $c\ge I(X;W)$ and $c+r\ge I(XY;W)$. (d) $\langle\mathcal N:p\rangle\le c[c\to c]$ iff there is $W$ with $I(X;Y|W)=0$ and $c\ge I(XY;W)$. (e) For $c,r\ge0$, $\langle\mathcal N_F\rangle\le c[c\to c]+r[cc]$ iff $c\ge C(\mathcal N)$ and $c+r\ge\max_pH(Y)$. (f) For $c,r\ge0$, $\langle\mathcal N\rangle\le c[c\to c]+r[cc]$ iff for every $p$ there is $W$ with $I(X;Y|W)=0$, $c\ge I(X;W)$ and $c+r\ge I(XY;W)$.
--
--   Differences from the source:
--   - correction: (e) iff c ≥ C(N) and r ≥ max_p H(Y) − max_p I(X;Y) → (e) iff c ≥ C(N) and c + r ≥ max_p H(Y); reason: the printed condition is not necessary: (c, r) = (max_p H(Y), 0) is achievable (Alice samples the output and sends it type-wise compressed) but violates r ≥ max H − max I whenever max_p H(Y) > C(N), e.g. a binary symmetric channel with crossover in (0, ½); the corrected form is (a)'s form and the converse of Sec. III-D (p. 18: 'we must have C + R ≥ H(Y)'), and agrees with the printed one at c = C(N)
--   - correction: (c) ⟨N : X⟩ → ⟨N : p⟩; reason: notation slip: X is the input random variable, p its law, as in (d) and Fig. 2
--   - reading: a random variable W with I(X;Y|W) = 0 → a joint law of (X, W, Y) on a finite alphabet W with (X,Y)-marginal p(x)N(y|x) and I(X;Y|W) = 0; reason: the paper's W is an auxiliary random variable on a finite alphabet (Wyner's common information, [89], [28])
--   - reading: (f) 'for all X' → for every input law p; reason: X is the input random variable
--   - encoding: local operations, n(1+δ) copies, error < ε → one-way protocols with stochastic kernels (all classical resources are forward), ⌈(1+δ)n c⌉ cbits and ⌈(1+δ)n r⌉ rbits, ℓ₁ error of the joint law of input and outputs (under p^{⊗n} for relative targets, for every x^n otherwise) at most ε; a feedback simulation outputs Alice's copy of y^n; reason: Sec. I-B and the protocols of Sec. III
--   - encoding: ⟨N_F⟩ / ⟨N_F : p⟩ as sources in 'N ≤ N_F', '⟨N:p⟩ ≤ ⟨N_F:p⟩' → channel uses robust to η-accurate implementations, with η > 0 that may depend on n (on p^{⊗m} for the relative source; exact uses on its support); reason: formalizes the guarantee of the relative resource and 'n(1+δ) copies of α' (p. 3)
--   - encoding: discrete memoryless channel → finite alphabets, nonempty input alphabet; reason: excludes only the empty alphabet
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Theorem 1, pp. 6-7

import Definitions.hex_06.hex_64.Def_QReverseShannon_Classical

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Theorem 1 (Classical Reverse Shannon
Theorem (CRST)), pp. 6-7: "Let N be a discrete memoryless classical channel with input X (a random
variable) and induced output Y = N(X). … Let `N_F` denote the feedback version of N, which gives
Alice a copy of Bob's output Y = N(X). Trivially `N ≤ N_F` and `⟨N : p⟩ ≤ ⟨N_F : p⟩` for all input
distributions p. (a) … `⟨N_F : p⟩ ≤ I(X;Y)[c → c] + H(Y|X)[cc]` (7). … for c and r nonnegative,
`⟨N_F : p⟩ ≤ c[c → c] + r[cc]` (8) iff `c ≥ I(X;Y)` and `c + r ≥ H(Y)`. (b) …
`⟨N_F⟩ ≤ C(N)[c → c] + (max_p H(Y) − C(N))[cc]` (9). (c) … `⟨N : X⟩ ≤ c[c → c] + r[cc]` (10) if and
only if there exists a random variable W with `I(X;Y|W) = 0`, such that `c ≥ I(X;W)` and
`c + r ≥ I(XY;W)`. (d) … `⟨N : p⟩ ≤ c[c → c]` (11) if and only if there exists W such that
`I(X;Y|W) = 0` and `c ≥ I(XY;W)`. (e) … For non-negative r and c, `⟨N_F⟩ ≤ c[c → c] + r[cc]` (12) iff
`c ≥ C(N) = max_p I(X;Y)` and `r ≥ max_p H(Y) − max_p I(X;Y)`. … (f) Without feedback we have, for
non-negative r and c, `⟨N⟩ ≤ c[c → c] + r[cc]` (13) if and only if for all X there exists W with
`I(X;Y|W) = 0`, such that `c ≥ I(X;W)` and `c + r ≥ I(XY;W)`."

Part (e) is stated in corrected form (`c + r ≥ max_p H(Y)`): the printed condition is not necessary
(see the item's differences).
-/

namespace QReverseShannon

/-- **Theorem 1 (Classical Reverse Shannon Theorem; (e) corrected).** For a discrete memoryless
channel `N` on finite alphabets: the trivial reductions, and parts (a)-(f), with `C(N) = max_p I(X;Y)`
and `W` ranging over finite auxiliary alphabets with `I(X;Y|W) = 0`. -/
theorem theorem_1 {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (N : X → Y → ℝ) (hN : IsStoch N) :
    -- trivially `N ≤ N_F` and `⟨N : p⟩ ≤ ⟨N_F : p⟩`
    (CReduces (chanSrcC N true none 0) (chanTgtC N none) ∧
      ∀ p : X → ℝ, IsDist p → CReduces (chanSrcC N true (some p) 0) (chanTgtC N (some p))) ∧
    -- (a), Eqs. (7)-(8)
    (∀ p : X → ℝ, IsDist p →
      CReduces (stdSrcC (mutXY p N) (condYX p N)) (chanFTgtC N (some p)) ∧
      ∀ c r : ℝ, 0 ≤ c → 0 ≤ r →
        (CReduces (stdSrcC c r) (chanFTgtC N (some p)) ↔ mutXY p N ≤ c ∧ entY p N ≤ c + r)) ∧
    -- (b), Eq. (9)
    CReduces (stdSrcC (capC N) (maxHY N - capC N)) (chanFTgtC N none) ∧
    -- (c), Eq. (10)
    (∀ p : X → ℝ, IsDist p → ∀ c r : ℝ, 0 ≤ c → 0 ≤ r →
      (CReduces (stdSrcC c r) (chanTgtC N (some p)) ↔
        ∃ (W : Type) (_ : Fintype W) (π : X × W × Y → ℝ), IsWynerAux p N π ∧
          mutXW π ≤ c ∧ mutXYW π ≤ c + r)) ∧
    -- (d), Eq. (11)
    (∀ p : X → ℝ, IsDist p → ∀ c : ℝ, 0 ≤ c →
      (CReduces (stdSrcC c 0) (chanTgtC N (some p)) ↔
        ∃ (W : Type) (_ : Fintype W) (π : X × W × Y → ℝ), IsWynerAux p N π ∧ mutXYW π ≤ c)) ∧
    -- (e), Eq. (12), corrected
    (∀ c r : ℝ, 0 ≤ c → 0 ≤ r →
      (CReduces (stdSrcC c r) (chanFTgtC N none) ↔ capC N ≤ c ∧ maxHY N ≤ c + r)) ∧
    -- (f), Eq. (13)
    (∀ c r : ℝ, 0 ≤ c → 0 ≤ r →
      (CReduces (stdSrcC c r) (chanTgtC N none) ↔
        ∀ p : X → ℝ, IsDist p → ∃ (W : Type) (_ : Fintype W) (π : X × W × Y → ℝ),
          IsWynerAux p N π ∧ mutXW π ≤ c ∧ mutXYW π ≤ c + r)) := by sorry

end QReverseShannon
