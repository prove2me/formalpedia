-- Prove2me | Theorems.hex_3f.hex_6a.Thm_FermiLindbladLearn_lemma_5_6
-- name    : FermiLindbladLearn.lemma_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:57:42.385684+00:00
-- url     : https://prove2.me/theorems/3f6a4f02-0933-589c-a62d-a3bc97bcc70c
-- title:
--   Lemma 5.6 — randomized pairing estimators: $\mathbb EX_\tau^2\le p_\tau^{-1}7^{w_*}$; common data from $\mathcal O(p_*^{-1}7^{w_*}\varepsilon_M^{-2}\log(2|\mathcal T|/\delta))$ shots
-- statement:
--   In the setting of Proposition 5.5, draw $s=(p_{\mathrm{in}},p_{\mathrm{out}})$ from a fixed, query-independent law on a finite set of pairs of perfect pairings. (i) For a query $\tau=(P,Q)$ with an accepted set $\mathcal A_\tau$ of pairings, all compatible with $P$ and $Q$, of probability $p_\tau>0$, and $w_*$ bounding the number of nonidentity block factors of $P$ and $Q$ on every accepted setting, $X_\tau:=p_\tau^{-1}1\{s\in\mathcal A_\tau\}Z^s_\tau$ (50) satisfies $\mathbb EX_\tau=2^{-|W|}\mathrm{tr}[P\Phi(Q)]$ and $\mathbb EX_\tau^2\le p_\tau^{-1}7^{w_*}$. (ii) There is an absolute constant $C$ such that if $p_\tau\ge p_*>0$ for every query of a finite nonempty query set $\mathcal T$, then for every $\varepsilon_M>0$ and $\delta\in(0,1)$ one common dataset of $N\le Cp_*^{-1}7^{w_*}\varepsilon_M^{-2}\log(2|\mathcal T|/\delta)$ independent shots (pairings redrawn per shot) estimates all overlaps to accuracy $\varepsilon_M$ simultaneously with probability at least $1-\delta$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\mathcal O(p_*^{-1}7^{w_*}\varepsilon_M^{-2}\log\frac{2|\mathcal T|}{\delta})$ samples → $N\le C\,p_*^{-1}7^{w_*}\varepsilon_M^{-2}\log(2|\mathcal T|/\delta)$ with one absolute constant $C$ fixed before all data; reason: the big-O hides an absolute constant (median of means and a union bound)
--   - encoding: the estimator of each overlap from the common dataset → an estimator `est` of the $N$ shot records, fixed before the channel $\Phi$; reason: the estimate is a function of the data only
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 5.6, p. 15

import Mathlib
import Definitions.hex_9b.hex_29.Def_FermiLindbladLearn_Shadow

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma 5.6 (Randomized pairing estimators), arXiv:2610.00448v1, pp. 15–16. In the setting of
Proposition 5.5, draw `s = (p_in, p_out)` from a fixed, query-independent law `w` on a finite set
`PP` of pairs of perfect pairings. (i) For a query `τ = (P, Q)` with an accepted set
`A_τ ⊆ PP` of pairings, all compatible with `P` and `Q`, of probability `p_τ > 0`, and `w*`
bounding the total number of nonidentity block factors on every accepted setting,
`X_τ := p_τ^{−1} 1{s ∈ A_τ} Z^s_τ` (50) satisfies `E X_τ = 2^{−|W|} tr[PΦ(Q)]` and
`E X_τ² ≤ p_τ^{−1} 7^{w*}`. (ii) There is an absolute constant `C` such that, if `p_τ ≥ p* > 0`
for all queries of a finite nonempty query set `𝒯`, then for every `ε_M > 0` and `δ ∈ (0, 1)`
one common dataset of `N ≤ C p*^{−1} 7^{w*} ε_M^{−2} log(2|𝒯|/δ)` independent shots (pairings
redrawn per shot) estimates all overlaps to accuracy `ε_M` with probability at least `1 − δ`. -/
theorem lemma_5_6 :
    (∀ {n : ℕ} (PP : Finset (PairPair n)) (w : PairPair n → ℝ),
      (∀ s ∈ PP, 0 ≤ w s) → ∑ s ∈ PP, w s = 1 →
      (∀ s ∈ PP, IsPairing Finset.univ s.1 ∧ IsPairing Finset.univ s.2) →
      ∀ (Φ : SOp n), IsChannel Φ → IsParityCov Φ →
      ∀ (sP sQ : ℤ), (sP = 1 ∨ sP = -1) → (sQ = 1 ∨ sQ = -1) → ∀ (AP AQ : Lab n)
        (Acc : Finset (PairPair n)), Acc ⊆ PP →
        (∀ s ∈ Acc, Compatible s.2 AP ∧ Compatible s.1 AQ) →
        ∀ wstar : ℕ, (∀ s ∈ Acc, wgt s.2 AP + wgt s.1 AQ ≤ wstar) →
        0 < ∑ s ∈ Acc, w s →
        ((shotExpect PP w Φ (fun s a y => (∑ s' ∈ Acc, w s')⁻¹ *
            (if s ∈ Acc then Zstat s sP AP sQ AQ a y else 0)) : ℝ) : ℂ) =
          ((2 : ℂ) ^ n)⁻¹ * (((sP : ℂ) • Gam n AP) * app Φ ((sQ : ℂ) • Gam n AQ)).trace ∧
        shotExpect PP w Φ (fun s a y => ((∑ s' ∈ Acc, w s')⁻¹ *
            (if s ∈ Acc then Zstat s sP AP sQ AQ a y else 0)) ^ 2) ≤
          (∑ s ∈ Acc, w s)⁻¹ * (7 : ℝ) ^ wstar) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (PP : Finset (PairPair n)) (w : PairPair n → ℝ),
      (∀ s ∈ PP, 0 ≤ w s) → ∑ s ∈ PP, w s = 1 →
      (∀ s ∈ PP, IsPairing Finset.univ s.1 ∧ IsPairing Finset.univ s.2) →
      ∀ (T : Finset (ℤ × Lab n × ℤ × Lab n)), T.Nonempty →
      (∀ τ ∈ T, (τ.1 = 1 ∨ τ.1 = -1) ∧ (τ.2.2.1 = 1 ∨ τ.2.2.1 = -1)) →
      ∀ (Acc : ℤ × Lab n × ℤ × Lab n → Finset (PairPair n)) (wstar : ℕ) (pstar : ℝ),
        (∀ τ ∈ T, Acc τ ⊆ PP ∧
          (∀ s ∈ Acc τ, Compatible s.2 τ.2.1 ∧ Compatible s.1 τ.2.2.2 ∧
            wgt s.2 τ.2.1 + wgt s.1 τ.2.2.2 ≤ wstar) ∧
          pstar ≤ ∑ s ∈ Acc τ, w s) → 0 < pstar →
      ∀ εM δ : ℝ, 0 < εM → 0 < δ → δ < 1 →
        ∃ N : ℕ, (N : ℝ) ≤ C * pstar⁻¹ * 7 ^ wstar * εM⁻¹ ^ 2 * Real.log (2 * T.card / δ) ∧
        ∃ est : (Fin N → (PairPair n × AxisSeed n) × Outcome n) →
            (ℤ × Lab n × ℤ × Lab n) → ℂ,
          ∀ (Φ : SOp n), IsChannel Φ → IsParityCov Φ →
            1 - δ ≤ shotIidProb PP w Φ N (fun ρ => ∀ τ ∈ T,
              ‖est ρ τ - ((2 : ℂ) ^ n)⁻¹ *
                (((τ.1 : ℂ) • Gam n τ.2.1) * app Φ ((τ.2.2.1 : ℂ) • Gam n τ.2.2.2)).trace‖ ≤ εM) := by sorry

end FermiLindbladLearn
