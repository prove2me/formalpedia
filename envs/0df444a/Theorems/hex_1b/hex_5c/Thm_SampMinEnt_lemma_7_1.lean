-- Prove2me | Theorems.hex_1b.hex_5c.Thm_SampMinEnt_lemma_7_1
-- name    : SampMinEnt.lemma_7_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:43.727482+00:00
-- url     : https://prove2.me/theorems/1b5c6adb-8633-54c6-9af7-06b213dc4f39
-- title:
--   Lemma 7.1 (corrected: integrality of $L^{1/4}$, $L^{3/4}/r$; strict bit bound for $L\ge2$), p. 42 — one round of Samp
-- statement:
--   Let $r\ge1$, $L=q^4$ with $r\mid q^3$ and $L\ge r^4$, and $\rho_{ZE}$ a state classical on the $L$-bit string $Z$. With $n=rq$ blocks of $t=q^3/r$ bits, $S$ a uniform $r$-subset of $[n]$ independent of $ZE$ and $Z'=\mathrm{Samp}(Z,r,S)$ (an $L^{3/4}$-bit string): for every $\tau\ge0$,
--   $$R^{\varepsilon'+\tau}_{\min}(Z'|ES)_\rho\ge R^\tau_{\min}(Z|ES)_\rho-\frac{5\log r}{r^{1/4}},\qquad\varepsilon'=5\cdot2^{-\sqrt r/8};$$
--   and the seed length satisfies $\lceil\log\binom{rL^{1/4}}r\rceil\le r\log L$, with $<$ when $L\ge2$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - correction: Samp on any L-bit string with L ≥ r^4 → L = q^4 with r ∣ q^3; reason: Figure 10 partitions Z into n = rL^{1/4} blocks of t = L^{3/4}/r bits, which exist only if L^{1/4} ∈ ℕ and r ∣ L^{3/4}; the source never states this. Excluded: every L that is not a fourth power q^4 with r ∣ q^3
--   - correction: 'these are less than r log L bits' → ≤ for every L, < when L ≥ 2; reason: at L = 1 (so r = 1) both sides are 0; the proof's bound gives < for q ≥ 2. Excluded from the strict clause: L = 1
--   - reading: S an independent uniform ⌈log binom(rL^{1/4}, r)⌉-bit string → S a uniform r-subset of [n]; reason: Figure 10: 'we slightly abuse notation by identifying the random bits with the subset'
--   - encoding: r fixed → r ≥ 1; reason: t = L^{3/4}/r needs r ≠ 0
--   - encoding: Z′ an L^{3/4}-bit string → Z′ indexed by Fin r × Fin t (rt = q^3 = L^{3/4} bits); reason: the concatenation of r blocks of t bits
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 7.1, p. 42 (PDF 42)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_13.hex_b8.Def_SampMinEnt_Samp

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 7.1, p. 42: "Let r be fixed, let ρ_ZE be a quantum state
where Z is an L-bitstring with L ≥ r^4. Let S be an independent, uniform ⌈log binom(rL^{1/4}, r)⌉-bit
string. (In particular, these are less than r log L bits.) Let Z′ be the L^{3/4}-bitstring
Z′ = Samp(Z, r, S). Then R^{ε′+τ}_min(Z′|ES)_ρ ≥ R^τ_min(Z|ES)_ρ − 5 log r/r^{1/4}, for all τ ≥ 0,
where ε′ = 5·2^{−√r/8}."
Integrality (unstated premise of Samp, Figure 10): `L^{1/4} = q ∈ ℕ` and `r ∣ q³ = L^{3/4}`, so that
`n = r q` blocks of `t = q³/r` bits exist; other `L` are excluded. The seed is identified with a
uniform `r`-subset of `[n]` (Figure 10); `ρ_{ZSE} = ρ_{ZE} ⊗ ρ_S`. `r ≥ 1`. The bit bound is
`⌈log binom(n, r)⌉ ≤ r log L`, strict for `L ≥ 2` (at `L = 1` both sides are 0).
-/

namespace SampMinEnt

/-- Lemma 7.1: one round of `Samp`. -/
theorem lemma_7_1 {E : Type} [Fintype E] [DecidableEq E] (r q L : ℕ) (hr : 1 ≤ r)
    (hL : L = q ^ 4) (hdiv : r ∣ q ^ 3) (hrL : r ^ 4 ≤ L)
    (ρ : Matrix ((Fin L → Bool) × E) ((Fin L → Bool) × E) ℂ) (hρ : IsDensity ρ)
    (hcl : IsClassicalOn ρ) :
    let n := r * q
    let t := q ^ 3 / r
    (∀ τ : ℝ, 0 ≤ τ →
      Rmin τ (withSeed (uniformSubsets n r) ρ) - ((5 * Real.logb 2 r / (r : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : EReal) ≤
        Rmin (5 * (2 : ℝ) ^ (-(Real.sqrt r / 8)) + τ)
          (seededOutput (fun z s => samp n r t z s) (uniformSubsets n r) ρ)) ∧
    ((⌈Real.logb 2 (Nat.choose n r)⌉₊ : ℝ) ≤ r * Real.logb 2 L) ∧
    (2 ≤ L → (⌈Real.logb 2 (Nat.choose n r)⌉₊ : ℝ) < r * Real.logb 2 L) := by sorry

end SampMinEnt
