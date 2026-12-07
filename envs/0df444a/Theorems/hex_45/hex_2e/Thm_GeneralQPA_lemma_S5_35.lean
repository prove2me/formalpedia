-- Prove2me | Theorems.hex_45.hex_2e.Thm_GeneralQPA_lemma_S5_35
-- name    : GeneralQPA.lemma_S5_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:27.997456+00:00
-- url     : https://prove2.me/theorems/452ecbd1-fec2-5f54-9984-4b0b0e3fc6ca
-- title:
--   Lemma S5.35 — polynomial tail bound at $\alpha=12\sqrt{\ln n/n}$
-- statement:
--   Let $p$ be a sorted spectrum, $d\ge2$, $c=12$ and $\alpha=c\sqrt{\ln n/n}$. For $n\ge e$ and $1<k<d$,
--
--   $$\Pr_{\mathrm{SW}(p,n)}\big(|\bar\Delta_{k-1,k}-D_{k-1,k}|\ge\alpha\ \vee\ |\bar\Delta_{k,k+1}-D_{k,k+1}|\ge\alpha\big)\le4n^{-3/2},$$
--
--   and for $k=1$ (resp. $k=d$) the single event $|\bar\Delta_{k,k+1}-D_{k,k+1}|\ge\alpha$ (resp. $|\bar\Delta_{k-1,k}-D_{k-1,k}|\ge\alpha$) has probability at most $2n^{-3/2}$.
--
--   Differences from the source:
--   - encoding: d (implicitly ≥ 2: row differences exist) → hypothesis 2 ≤ d; reason: the events need an adjacent row
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S5.35, p. 65 (PDF 81)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.35 (Polynomial tail bound), PDF 81. With `α = c √(ln n / n)`, `c = 12`, and `n ≥ e`:
for `1 < k < d`, `Pr(|∆̄_{k−1,k} − D_{k−1,k}| ≥ α ∨ |∆̄_{k,k+1} − D_{k,k+1}| ≥ α) ≤ 4 n^{−3/2}`
(Eq. (S485)); for `k = 1` or `k = d` only the one existing row difference enters and the factor
`4` becomes `2`. Probabilities under `SW(p, n)`, `p` sorted. -/
theorem lemma_S5_35 {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (k : Fin d)
    (n : ℕ) (hn : Real.exp 1 ≤ n) :
    let α : ℝ := cConst * Real.sqrt (Real.log n / n)
    let dev : YD d → Fin d → ℝ := fun ς j =>
      if h : j.val + 1 < d then |((ς j - ς (nextRow j h) : ℤ) : ℝ) / n - adjSpecGap p j| else 0
    (∀ h : 0 < k.val, k.val + 1 < d →
      swPr p n (fun ς => α ≤ dev ς ⟨k.val - 1, by omega⟩ ∨ α ≤ dev ς k) ≤
        4 * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    (k.val = 0 → swPr p n (fun ς => α ≤ dev ς k) ≤ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    (∀ h : 0 < k.val, k.val + 1 = d →
      swPr p n (fun ς => α ≤ dev ς ⟨k.val - 1, by omega⟩) ≤ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by sorry

end GeneralQPA
