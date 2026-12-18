-- Prove2me | Theorems.hex_2f.hex_b2.Thm_GeneralQPA_lemma_S4_27
-- name    : GeneralQPA.lemma_S4_27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:04.025856+00:00
-- url     : https://prove2.me/theorems/2fb2b910-dc07-5722-8fef-f8393e21b716
-- title:
--   Lemma S4.27 — leading-order squared F-symbols $A_i$ and their value $\delta_{i,k}$ for overhang removal
-- statement:
--   For $[\varsigma]\vdash_d n$ and an environment $[\lambda]$ let $R^{[\lambda]}=[\bar\varsigma-\bar\lambda]$ (removal rates) and $R=\sum_iR^{[\lambda]}_i$. Then:
--
--   1. validity of $[\lambda]$ is equivalent to $0\le R^{[\lambda]}_j\le\bar\Delta_{j,j+1}$ for all $j$ ($\bar\Delta_{d,d+1}=\infty$);
--   2. if $R\ne0$ and $\bar\Delta_{i,j}\ne0$ for $j\ne i$, the squared F-symbol satisfies
--   $$F\big[[\lambda]\,[m-1]\,[1];[\varsigma-e_i]\,[m];[\varsigma]\big]^2=A_i([\bar\varsigma],R^{[\lambda]})+O_{d,\bar\Delta,R^{[\lambda]}}(n^{-1}),\qquad A_i([\bar\varsigma],R)=\frac1R\frac{\prod_{j=1}^d(\bar\Delta_{i,j}+R_j)}{\prod_{j\ne i}\bar\Delta_{i,j}};$$
--   3. for the overhang rates $R^{[\mu]}$ of Eq. (S237) ($0$ above $k$, $\bar\Delta_{i,i+1}$ for $k\le i<i^*$, $R-\bar\Delta_{k,i^*}$ at $i^*=\min\{i\mid\bar\Delta_{k,i+1}>R\}$, $0$ below), $A_i([\bar\varsigma],R^{[\mu]})=\delta_{i,k}$.
--
--   Differences from the source:
--   - reading: O_{d,∆̄,R^{[λ]}}(n^{−1}) (no superscript (n)) → a constant K([ς̄], R^{[λ]}) depending only on the normalized diagram and rates, valid for every n ≥ 1; reason: Section S1 A: an O without (n) holds uniformly in n
--   - generalization: A_i([ς̄], R^{[µ]}) = δ_{i,k} for normalized diagrams [ς̄] → for every real nonincreasing x with distinct entries and every R > 0; reason: the identity is algebraic (a telescoping product); normalized diagrams are a special case
--   - encoding: F-symbol F[[λ][m−1][1]; [ς−e_i][m]; [ς]] → fSymbol: the square root of Eq. (S19)'s radicand when [ς − e_i] is valid, 0 otherwise; reason: Eq. (S19)
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.27, p. 37 (PDF 53)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.27 (Leading-order F-symbol expansion for overhang removal), PDF 53. With removal
rates `R^{[λ]} = [ς̄ − λ̄]`, `R = Σ_j R^{[λ]}_j`:
(i) validity of `[λ]` is equivalent to `0 ≤ R^{[λ]}_j ≤ ∆̄_{j,j+1}` (`∆̄_{d,d+1} = ∞`);
(ii) if `R ≠ 0` and `∆̄_{i,j} ≠ 0` for `j ≠ i`, then `F² = A_i([ς̄], R^{[λ]}) + O_{d,∆̄,R^{[λ]}}(n^{−1})`
(Eqs. (S235)–(S236)), the constant depending only on `[ς̄]` and `R^{[λ]}`;
(iii) for the overhang rates `R^{[µ]}` (Eq. (S237)), `A_i([ς̄], R^{[µ]}) = δ_{i,k}` (Eq. (S238)). -/
theorem lemma_S4_27 {d : ℕ} (k : Fin d) :
    (∀ n : ℕ, 0 < n → ∀ ς lam : YD d,
      ((∀ i, lam i ≤ ς i) ∧ ∀ i (h : i.val + 1 < d), ς (nextRow i h) ≤ lam i) ↔
        IsValidRates (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n)) ∧
    (∃ K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ς ∈ partitionsOf d n,
      ∀ m : ℕ, 1 ≤ m → ∀ lam : YD d, IsValidEnv ς lam m → ∀ i : Fin d,
        (∀ j, j ≠ i → nGap (normalized ς n) i j ≠ 0) →
          |fSymbol ς lam m i ^ 2 -
              Acoef (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) i| ≤
            K (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) / n) ∧
    (∀ x : Fin d → ℝ, Antitone x → (∀ i j, i ≠ j → x i ≠ x j) → ∀ R : ℝ, 0 < R →
      ∀ i, Acoef x (overhangRates x k R) i = if i = k then 1 else 0) := by sorry

end GeneralQPA
